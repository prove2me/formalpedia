-- Prove2me | solution 1 for GlobalTheory.SeparatingSeq.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:29.673289+00:00
-- url     : https://prove2.me/submissions/2edddf4c-3286-4b2a-830f-10d2f28034e6

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEmbeddingCongrIntegralCharacter
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsLadicSeparatingSequenceEmbeddings
import Theorems.hex_c0.hex_d4.Thm_GlobalTheory_SeparatingSeq_ge_of_mul_unit
import Theorems.hex_f3.hex_d5.Thm_GlobalTheory_SeparatingSeq_ge_pow_pow_sub
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_68.hex_77.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_l
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_2d.hex_84.Thm_GlobalTheory_ResidueChar_main
import Theorems.hex_f6.hex_19.Thm_GlobalTheory_TeichSeq_mm_of_ge_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SeparatingSeq
open TeichSeq
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.SeparatingSeq
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] (d : ℕ) [NeZero d] (em : ZMod d → (O →+* C)), (∀ a x, V.Ge 0 (em a x)) → (∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) → (∃ ε : O, (∃ y, ε * ε - ε = (V.l : O) * y) ∧ (∀ a, V.MM (em a ε - 1)) ∧ ∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y) → ∃ s : ℕ → O, (∀ n, ∃ y, s (n + 1) - s n = (V.l : O) ^ n * y) ∧ (∀ (a : ZMod d) (K : ℕ), ∃ n0, ∀ n ≥ n0, V.Ge K (1 - em a (s n))) ∧ ∀ φ : O →+* C, (∀ x, V.Ge 0 (φ x)) → (∀ a, ∃ x, V.v (em a x - φ x) = 0) → ∀ K : ℕ, ∃ n0, ∀ n ≥ n0, V.Ge K (0 - φ (s n)) := by
  intro C _ _ V O _ d _ em hint hfrob ⟨ε, ⟨y0, hε2⟩, hε1, hεP⟩
  have hεpow : ∀ n, (V.l : O) ∣ ε ^ (n + 1) - ε := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have : ε ^ (n + 1 + 1) - ε = (ε ^ (n + 1) - ε) * ε + (ε * ε - ε) := by ring
      rw [this]
      exact dvd_add (ih.mul_right _) ⟨y0, hε2⟩
  have hprod : ∀ ψ : O →+* C, (∀ x, V.Ge 0 (ψ x)) → V.Ge 1 ((ψ ε - 1) * ψ ε) := fun ψ hψ => by
    have h1 : (ψ ε - 1) * ψ ε = ψ y0 * (V.l : C) := by
      have := congrArg ψ hε2
      rw [map_sub, map_mul, map_mul, map_natCast] at this
      linear_combination this
    rw [h1]
    exact (hψ y0).mul_int VF.ge_l
  have hnot : ∀ t : C, V.MM t → ¬ V.MM (t - 1) := fun t h1 h2 => by
    have h3 : V.MM (-(t - 1)) := by unfold VF.MM; rw [V.v.map_neg]; exact h2
    have h4 : 0 < V.v (t + -(t - 1)) := V.v.map_lt_add h1 h3
    simp at h4
  refine ⟨fun n => ε ^ V.l ^ n, fun n => ?_, fun a K => ⟨K, fun n hn => ?_⟩,
    fun φ hφ hsep K => ⟨K, fun n hn => ?_⟩⟩
  · have h1 := hεpow (V.l - 1)
    rw [Nat.sub_add_cancel V.l_prime.one_lt.le] at h1
    have h2 := (pow_dvd_pow _ (Nat.le_succ n)).trans (dvd_sub_pow_of_dvd_sub h1 n)
    rw [← pow_mul, ← pow_succ'] at h2
    exact h2
  · have h1 : V.Ge 1 (em a ε - 1) :=
      ge_of_mul_unit (hint a ε) (fun h => hnot _ h (hε1 a)) (hprod _ (hint a))
    have h2 := (ge_pow_pow_sub (hint a ε) VF.Ge.one h1 n).neg
    rw [one_pow, neg_sub, ← map_pow] at h2
    exact h2.mono (by exact_mod_cast hn)
  · have hm : V.MM (φ ε) := by
      by_contra hu
      obtain ⟨a, ha⟩ := ResidueChar.main C V O d em hint hfrob φ hφ (fun x hx => by
        obtain ⟨y, hy⟩ := hεP x hx
        have h1 : φ x * φ ε = φ y * (V.l : C) := by
          have := congrArg φ hy
          rw [map_mul, map_mul, map_natCast] at this
          linear_combination this
        refine mm_of_ge_one V (ge_of_mul_unit (hφ ε) hu ?_)
        rw [h1]
        exact (hφ y).mul_int VF.ge_l)
      obtain ⟨x, hx⟩ := hsep a
      have h2 : 0 < V.v (φ x - em a x) := ha x
      rw [← neg_sub, V.v.map_neg, hx] at h2
      exact lt_irrefl _ h2
    have h1 : V.Ge 1 (φ ε - 0) := by
      rw [sub_zero]
      refine ge_of_mul_unit ((hφ ε).sub VF.Ge.one) (hnot _ hm) ?_
      rw [mul_comm]
      exact hprod φ hφ
    have h2 := (ge_pow_pow_sub (hφ ε) (VF.Ge.zero 0) h1 n).neg
    rw [zero_pow (pow_ne_zero _ V.l_prime.ne_zero), neg_sub, ← map_pow] at h2
    exact h2.mono (by exact_mod_cast hn)
end GlobalTheory.SeparatingSeq
