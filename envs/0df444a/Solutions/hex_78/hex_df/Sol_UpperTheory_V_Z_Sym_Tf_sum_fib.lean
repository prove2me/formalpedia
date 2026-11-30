-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.sum_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:12:00.884129+00:00
-- url     : https://prove2.me/submissions/fe54f8a7-6829-4b32-9e01-9e9866b89d01

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Γ Y V : Type} [Group Γ] [MulAction Γ Y] [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution {A B : Type} (m : A → B) (F : A → V) (F' : B → V) (c : B → ℕ) (hB : (Function.support F').Finite)
    (hc : ∀ b, F' b ≠ 0 → c b ≠ 0 ∧ Nat.card {a // m a = b} = c b) (hF : ∀ a, F a = (c (m a) : ℂ)⁻¹ • F' (m a)) :
    (Function.support F).Finite ∧ ∑ᶠ a, F a = ∑ᶠ b, F' b := by
  classical
  have hfibfin : ∀ b, F' b ≠ 0 → {a | m a = b}.Finite := by
    intro b hb
    have h1 := hc b hb
    have hne : Nat.card {a // m a = b} ≠ 0 := by rw [h1.2]; exact h1.1
    exact Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero hne)
  have hsuppF : Function.support F ⊆ ⋃ b ∈ Function.support F', {a | m a = b} := by
    intro a ha
    refine Set.mem_iUnion₂.mpr ⟨m a, fun h0 => ha ?_, rfl⟩
    rw [hF, h0, smul_zero]
  have hfin : (Function.support F).Finite :=
    (hB.biUnion fun b hb => hfibfin b hb).subset hsuppF
  refine ⟨hfin, ?_⟩
  set s := hfin.toFinset with hs
  set T := hB.toFinset with hT
  rw [finsum_eq_sum_of_support_subset F (s := s) (by simp [s]),
    finsum_eq_sum_of_support_subset F' (s := T) (by simp [T])]
  have hmaps : ∀ a ∈ s, m a ∈ T := by
    intro a ha
    have ha' : F a ≠ 0 := by simpa [s] using ha
    have : F' (m a) ≠ 0 := fun h0 => ha' (by rw [hF, h0, smul_zero])
    simpa [T] using this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hbT => ?_
  have hb' : F' b ≠ 0 := by simpa [T] using hbT
  obtain ⟨hcb, hcard⟩ := hc b hb'
  have hset : (↑(s.filter (fun a => m a = b)) : Set A) = {a | m a = b} := by
    ext a
    simp only [Finset.coe_filter, Set.mem_setOf_eq, s, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [hF, h]
      exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hcb)) hb'
  have hcard' : (s.filter (fun a => m a = b)).card = c b := by
    rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]
    exact hcard
  rw [Finset.sum_congr rfl (g := fun _ => (c b : ℂ)⁻¹ • F' b)]
  · rw [Finset.sum_const, hcard', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcb), one_smul]
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [hF, ha.2]
end UpperTheory.V.Z.Sym.Tf
