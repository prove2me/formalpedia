-- Prove2me | solution 1 for GlobalTheory.TorsionMatrix.norm_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:27:42.420736+00:00
-- url     : https://prove2.me/submissions/ab1a5710-f405-43ab-87ce-a0bb30b0ba6c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_da.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TateBasisMatrix
import Definitions.hex_94.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormCardQuotientSpan
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MatrixPolynomialDetNormFixedPoints
import Theorems.hex_99.hex_f7.Thm_GlobalTheory_TorsionMatrix_norm_index_range
import Theorems.hex_9d.hex_17.Thm_GlobalTheory_TorsionMatrix_norm_card_eq_torsion
import Theorems.hex_ae.hex_5f.Thm_GlobalTheory_TorsionMatrix_card_ker_eq_index
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_TorsionMatrix_ev_apply
import Theorems.hex_23.hex_3f.Thm_GlobalTheory_TorsionMatrix_nsmul_ev
import Theorems.hex_00.hex_20.Thm_GlobalTheory_TorsionMatrix_map_ev
import Theorems.hex_c6.hex_cc.Thm_GlobalTheory_TorsionMatrix_ev_injective
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TorsionMatrix
open Matrix
namespace GlobalTheory.TorsionMatrix
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] {κ Q : Type} [Fintype κ] [DecidableEq κ]
    [AddCommGroup Q] (τ : κ → ℕ → Q) (h1 : ∀ i n, (l ^ (n + 1)) • τ i n = 0)
    (hb : ∀ n (x : Q), (l ^ (n + 1)) • x = 0 →
      ∃! t : κ → ZMod (l ^ (n + 1)), ∑ j, (t j).val • τ j n = x)
    (f : Q →+ Q) (M : Matrix κ κ ℤ_[l])
    (hM : ∀ j n, f (τ j n) = ∑ k, (PadicInt.toZModPow (n + 1) (M k j)).val • τ k n)
    [Finite f.ker] : ‖M.det‖ = ‖((Nat.card f.ker : ℕ) : ℚ_[l])‖ := by
  have hev : ∀ n t, f (ev (fun i => τ i n) (fun i => h1 i n) t) =
      ev (fun i => τ i n) (fun i => h1 i n) ((M.map (PadicInt.toZModPow (n + 1))) *ᵥ t) :=
    fun n => map_ev f _ _ _ fun j => hM j n
  have hinj : ∀ n, Function.Injective (ev (fun i => τ i n) (fun i => h1 i n)) :=
    fun n => ev_injective _ (hb n)
  have hc0 : Nat.card f.ker ≠ 0 := Nat.card_pos.ne'
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv0
    funext i
    have key : ∀ n, PadicInt.toZModPow (n + 1) (Nat.card f.ker • v i) = 0 := by
      intro n
      have hk : ev (fun i => τ i n) (fun i => h1 i n) (PadicInt.toZModPow (n + 1) ∘ v) ∈ f.ker := by
        rw [AddMonoidHom.mem_ker, hev]
        have : (M.map (PadicInt.toZModPow (n + 1))) *ᵥ (PadicInt.toZModPow (n + 1) ∘ v) = 0 := by
          funext k
          rw [← RingHom.map_mulVec, hv]
          simp
        rw [this, map_zero]
      have h2 := congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, hk⟩ : f.ker)))
      rw [AddSubgroup.coe_nsmul, ← map_nsmul, ZeroMemClass.coe_zero,
        map_eq_zero_iff _ (hinj n)] at h2
      rw [map_nsmul]
      exact congrFun h2 i
    have : Nat.card f.ker • v i = 0 := by
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      rw [map_zero]
      cases n with
      | zero =>
        have : Subsingleton (ZMod (l ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero l)
        exact Subsingleton.elim _ _
      | succ n => exact key n
    rw [nsmul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 hc0)
  set n := M.det.valuation + Nat.card f.ker with hn
  obtain ⟨c, hc⟩ : M.det ∣ (l : ℤ_[l]) ^ (n + 1) := by
    rw [PadicInt.unitCoeff_spec hdet, Units.mul_left_dvd]
    exact pow_dvd_pow _ (by omega)
  have a1 : M * (c • M.adjugate) = ((l : ℤ_[l]) ^ (n + 1)) • 1 := by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, hc, mul_comm]
  have a2 : (c • M.adjugate) * M = ((l : ℤ_[l]) ^ (n + 1)) • 1 := by
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, hc, mul_comm]
  rw [norm_index_range l M hdet, ← card_ker_eq_index l M _ _ a1 a2,
    norm_card_eq_torsion l f.ker (n + 1) (by omega)]
  congr 2
  refine Nat.card_eq_of_bijective (fun t => ⟨⟨ev (fun i => τ i n) (fun i => h1 i n) t.1, ?_⟩,
    Subtype.ext (nsmul_ev _ _ _)⟩) ⟨fun a b hab => ?_, fun x => ?_⟩
  · rw [AddMonoidHom.mem_ker, hev, t.2, map_zero]
  · exact Subtype.ext (hinj n (congrArg (fun z => z.1.1) hab))
  · obtain ⟨t, ht, -⟩ := hb n x.1.1 (congrArg Subtype.val x.2)
    refine ⟨⟨t, hinj n ?_⟩, Subtype.ext (Subtype.ext ht)⟩
    rw [← hev, ev_apply, ht, map_zero]
    exact x.1.2
end GlobalTheory.TorsionMatrix
