-- Prove2me | solution 1 for GlobalTheory.EisM.fd_volume_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:02:59.666044+00:00
-- url     : https://prove2.me/submissions/fe2b7af4-ac07-414a-9f7b-2a6f721fa625

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnFdImPowMulExp
import Theorems.hex_a3.hex_3a.Thm_GlobalTheory_EisM_fd_half_le_im
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution : volume ModularGroup.fd < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  set S : Set ℂ := Complex.re ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∩ Complex.im ⁻¹' Set.Ici (1 / 2 : ℝ)
    with hS
  have hsub : ((↑) '' ModularGroup.fd : Set ℂ) ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨abs_le.1 hz.2, fd_half_le_im hz⟩
  have hSm : MeasurableSet S :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Ici)
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  rw [← lintegral_indicator hSm]
  set g : ℂ → ENNReal := fun z => ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) with hg
  have e := (Complex.volume_preserving_equiv_real_prod.symm _).lintegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (S.indicator g)
  rw [← e]
  have hle : ∀ p : ℝ × ℝ, S.indicator g (Complex.measurableEquivRealProd.symm p) ≤
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ => (1 : ENNReal)) p.1 *
      (Set.Ici (1 / 2 : ℝ)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) p.2 := by
    rintro ⟨x, y⟩
    have hsy : Complex.measurableEquivRealProd.symm (x, y) = ⟨x, y⟩ := rfl
    rw [hsy]
    by_cases hm : (⟨x, y⟩ : ℂ) ∈ S
    · obtain ⟨hx, hy⟩ := id hm
      have hx' : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := hx
      have hy' : y ∈ Set.Ici (1 / 2 : ℝ) := hy
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx', Set.indicator_of_mem hy', one_mul]
      apply le_of_eq
      simp only [hg]
      rw [ENNReal.ofReal]
      congr 1
      ext
      simp [sq_abs]
      positivity
    · rw [Set.indicator_of_notMem hm]
      exact bot_le
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [Measure.volume_eq_prod, lintegral_prod_mul (aemeasurable_const.indicator measurableSet_Icc)
    ((by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (1 / y ^ 2)).aemeasurable.indicator
      measurableSet_Ici)]
  rw [lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ici,
    setLIntegral_const, one_mul, Real.volume_Icc]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have h' : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Set.Ici (1 / 2 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (0 : ℝ) ≤ y := le_trans (by norm_num) (le_of_lt hy)
    simp only
    rw [Real.rpow_neg hy0, Real.rpow_two, one_div]
  exact h'.lintegral_lt_top
end GlobalTheory.EisM
