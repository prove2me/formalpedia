-- Prove2me | solution 1 for GlobalTheory.IdemRange.limit_idempotent_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:37.293046+00:00
-- url     : https://prove2.me/submissions/43971ec1-c418-4b60-9706-fa20fb15b9f4

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_fa.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEmbeddingCongrIntegralCharacterStatement
import Definitions.hex_b0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RingHomEqOfCongruentIntegralUnramifiedStatement
import Definitions.hex_1a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorOfGeneralizedEigenUnramifiedStatement
import Definitions.hex_81.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralCharacterGeneralizedEigenStatement
import Definitions.hex_0b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LimitIdempotentRangeLeSumEigenspaces
import Theorems.hex_33.hex_b9.Thm_GlobalTheory_IdemRange_mm_neg
import Theorems.hex_f9.hex_27.Thm_GlobalTheory_IdemRange_mm_mul
import Theorems.hex_5b.hex_8b.Thm_GlobalTheory_IdemRange_mm_or
import Theorems.hex_e4.hex_7c.Thm_GlobalTheory_IdemRange_mm_l
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_IdemRange_eq_zero_of_ge_all
import Theorems.hex_e1.hex_5c.Thm_GlobalTheory_IdemRange_ge_l_pow
import Theorems.hex_dd.hex_69.Thm_GlobalTheory_IdemRange_ge_of_unit_mul
import Theorems.hex_2b.hex_ed.Thm_GlobalTheory_IdemRange_exists_lower_vec
import Theorems.hex_08.hex_0f.Thm_GlobalTheory_IdemRange_ge_mulVec
import Theorems.hex_86.hex_63.Thm_GlobalTheory_IdemRange_ge_pow_mulVec
import Theorems.hex_c5.hex_7e.Thm_GlobalTheory_IdemRange_uniform
import Theorems.hex_15.hex_e6.Thm_GlobalTheory_IdemRange_frob_iter
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_e3.hex_33.Thm_Formalism_L2_FormalSeriesBounds_Sys_mem
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_7a.hex_fe.Thm_GlobalTheory_CongruentCharacters_eq_zero_of_ge_all
import Theorems.hex_7b.hex_51.Thm_GlobalTheory_CongruentCharacters_mm_l
import Theorems.hex_87.hex_a8.Thm_GlobalTheory_CongruentCharacters_mm_neg
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_T_eigenvector_of_generalized_eigen_unramified
import Theorems.hex_2f.hex_93.Thm_GlobalTheory_T_exists_embedding_congr_integral_character
import Theorems.hex_3f.hex_a4.Thm_GlobalTheory_T_exists_integral_character_generalizedEigen
import Theorems.hex_3f.hex_34.Thm_GlobalTheory_T_ringHom_eq_of_congruent_integral_unramified
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_TeichSeq_frob_iter
import Theorems.hex_99.hex_3a.Thm_GlobalTheory_TeichSeq_ge_l_pow
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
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
open Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.IdemRange
namespace GlobalTheory.IdemRange
theorem _root_.solution : ∀ (C : Type) [Field C] [IsAlgClosed C] (V : VF C) (O : Type) [CommRing O] (κ : Type) [Fintype κ] [DecidableEq κ] (L : O →+* Matrix κ κ C), (∀ x i j, V.Ge 0 (L x i j)) → ∀ (d : ℕ) [NeZero d] (em : ZMod d → (O →+* C)), (∀ a x, V.Ge 0 (em a x)) → (∀ a x, V.MM (em (a + 1) x - em a x ^ V.l)) → ∀ ε : O, (∃ y, ε * ε - ε = (V.l : O) * y) → (∀ x : O, (∀ a, V.MM (em a x)) → ∃ y, ε * x = (V.l : O) * y) → ∀ E : Matrix κ κ C, (∀ (N : ℕ) (v : κ → C) i, ∃ n0 : ℕ, ∀ n ≥ n0, V.Ge N (E.mulVec v i - (L (ε ^ (V.l ^ n))).mulVec v i)) → ∀ v : κ → C, ∃ w : ZMod d → κ → C, (∀ a x, (L x).mulVec (w a) = em a x • w a) ∧ E.mulVec v = ∑ a, w a := by
  intro C _ _ V O _ κ _ _ L hL d _ em h0 h1 ε hε hP E hE v
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hF : ∀ x : O, ∃ y, ε * (x ^ (V.l ^ d) - x) = (V.l : O) * y := by
    intro x
    apply hP
    intro a
    have := mm_neg (frob_iter em h0 h1 a x d)
    simpa using this
  have hzero : ∃ w : ZMod d → κ → C, (∀ a x, (L x).mulVec (w a) = em a x • w a) ∧
      (0 : κ → C) = ∑ a, w a := ⟨0, by simp, by simp⟩
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun x : O => Matrix.toLin' (L x))
    (fun x y _ => by
      show Matrix.toLin' (L x) * Matrix.toLin' (L y) = Matrix.toLin' (L y) * Matrix.toLin' (L x)
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul, ← map_mul, ← map_mul, mul_comm])
    (fun x => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hv : v ∈ ⨆ χ : O → C, ⨅ x, Module.End.maxGenEigenspace (Matrix.toLin' (L x)) (χ x) := by
    rw [htop]; trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simpa using hzero
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, hw'⟩ := hx
    obtain ⟨u, hu, hu'⟩ := hy
    refine ⟨w + u, fun a x => ?_, ?_⟩
    · simp [Matrix.mulVec_add, hw, hu]
    · simp [Matrix.mulVec_add, hw', hu', Finset.sum_add_distrib]
  | mem χ v hv =>
    have hgen : ∀ x, ∃ k : ℕ, ((L x - χ x • (1 : Matrix κ κ C)) ^ k).mulVec v = 0 := by
      intro x
      have := (Submodule.mem_iInf _).mp hv x
      rw [Module.End.mem_maxGenEigenspace] at this
      obtain ⟨k, hk⟩ := this
      refine ⟨k, ?_⟩
      rw [← Matrix.toLin'_apply, Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
      exact hk
    by_cases hv0 : v = 0
    · subst hv0; simpa using hzero
    obtain ⟨ψ, hψχ, hψ⟩ := GlobalTheory.T.exists_integral_character_generalizedEigen C V O κ L hL χ v hv0 hgen
    by_cases hw0 : E.mulVec v = 0
    · rw [hw0]; exact hzero
    set w := E.mulVec v with hwdef
    have hEu : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ i,
        V.Ge N (w i - (L (ε ^ (V.l ^ n))).mulVec v i) := fun N => uniform (hE N v)
    have hgenw : ∀ x, ∃ k : ℕ, ((L x - ψ x • (1 : Matrix κ κ C)) ^ k).mulVec w = 0 := by
      intro x
      obtain ⟨k, hk⟩ := hgen x
      rw [← hψχ] at hk
      refine ⟨k, funext fun i => eq_zero_of_ge_all (V := V) fun N => ?_⟩
      obtain ⟨n, hn⟩ := hEu N
      have hint : ∀ i j, V.Ge 0 ((L x - ψ x • (1 : Matrix κ κ C)) i j) := by
        intro i j
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        refine (hL x i j).sub ((hψ x).mul_int ?_)
        rw [← map_one L]; exact hL 1 i j
      have hc : Commute (L x - ψ x • (1 : Matrix κ κ C)) (L (ε ^ (V.l ^ n))) := by
        refine Commute.sub_left ((Commute.all _ _).map L) ?_
        exact (Commute.one_left _).smul_left _
      have h2 := ge_pow_mulVec hint (v := w - (L (ε ^ (V.l ^ n))).mulVec v) (hn n le_rfl) k i
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec v _ (L _), (hc.pow_left k).eq, ← Matrix.mulVec_mulVec, hk,
        Matrix.mulVec_zero, sub_zero] at h2
      exact h2
    have hfix : ∀ (N : ℕ) i, ∃ n0 : ℕ, ∀ n ≥ n0,
        V.Ge N (w i - (L (ε ^ (V.l ^ n))).mulVec w i) := by
      intro N i
      obtain ⟨n0, hn0⟩ := hEu N
      obtain ⟨b, hb⟩ := exists_lower_vec (V := V) v
      refine ⟨max n0 (N + b), fun n hn => ?_⟩
      have hn1 : n0 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N + b ≤ n := le_trans (le_max_right _ _) hn
      obtain ⟨y, hy⟩ := hε
      obtain ⟨z, hz⟩ := dvd_sub_pow_of_dvd_sub (p := V.l) (a := ε * ε) (b := ε) ⟨y, hy⟩ n
      rw [mul_pow] at hz
      set e := ε ^ (V.l ^ n) with he
      have hA := hn0 n hn1 i
      have hB := ge_mulVec (hL e) (v := w - (L e).mulVec v) (hn0 n hn1) i
      have hC : V.Ge N ((L (e * e - e)).mulVec v i) := by
        rw [hz, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ← nsmul_eq_mul,
          ← Nat.cast_smul_eq_nsmul C, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
        refine ((ge_l_pow (n + 1)).mul (ge_mulVec (hL z) hb i)).mono ?_
        have : (N : ℝ) + b ≤ n := by exact_mod_cast hn2
        push_cast; linarith
      have h3 := (hA.sub hB).sub hC
      convert h3 using 1
      simp only [map_sub, map_mul, Matrix.mulVec_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        Pi.sub_apply]
      ring
    have heig := GlobalTheory.T.eigenvector_of_generalized_eigen_unramified C V O κ L hL d hd ε hε hF ψ w hψ hgenw hfix
    have hnot : ¬ V.MM (ψ ε) := by
      intro hm
      apply hw0
      funext i
      refine eq_zero_of_ge_all (V := V) fun N => ?_
      obtain ⟨n, hn⟩ := hfix N i
      have h2 := hn n le_rfl
      rw [heig, Pi.smul_apply, smul_eq_mul, ← one_sub_mul] at h2
      refine ge_of_unit_mul ?_ h2
      obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n V.l_prime.ne_zero)
      rw [hm', map_pow, pow_succ']
      exact mm_mul hm ((hψ ε).pow _)
    have hl : ∀ x y : O, ε * x = (V.l : O) * y → V.MM (ψ x) := by
      intro x y hxy
      have h2 : V.MM (ψ ε * ψ x) := by
        rw [← map_mul, hxy, map_mul, map_natCast]
        exact mm_mul mm_l (hψ y)
      exact (mm_or h2).resolve_left hnot
    have hone : V.MM (ψ ε - 1) := by
      obtain ⟨y, hy⟩ := hε
      have := hl (ε - 1) y (by rw [← hy]; ring)
      simpa using this
    obtain ⟨a, ha⟩ := GlobalTheory.T.exists_embedding_congr_integral_character C V O d em h0 h1 ψ hψ fun x hx => by
      obtain ⟨y, hy⟩ := hP x hx
      exact hl x y hy
    have hψa := GlobalTheory.T.ringHom_eq_of_congruent_integral_unramified C V O d hd ε hε hF ψ (em a) hψ (h0 a) hone ha
    refine ⟨Pi.single a w, fun b x => ?_, by simp⟩
    by_cases hb : b = a
    · subst hb; rw [Pi.single_eq_same, heig, hψa]
    · simp [Pi.single_eq_of_ne hb]
end GlobalTheory.IdemRange
