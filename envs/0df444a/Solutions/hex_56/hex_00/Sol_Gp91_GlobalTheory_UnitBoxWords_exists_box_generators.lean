-- Prove2me | solution 1 for Gp91.GlobalTheory.UnitBoxWords.exists_box_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T03:56:42.729552+00:00
-- url     : https://prove2.me/submissions/e9b59890-5b87-4d1a-b4d2-014f6df7dc93

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9d.hex_dc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_KFiniteDerivativesFiniteSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.UnitBoxWords
open PI.UpqRep GlobalTheory.DerivedAction
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ}
namespace Gp91.GlobalTheory.UnitBoxWords
theorem _root_.solution (k r : ℕ) : ∃ (J : Type) (_ : Fintype J) (Z : J → Mx k r),
    (∀ j, InLieHpk k r (Z j)) ∧ ∀ Y, B.unitLie k r Y → ∃ c : J → ℝ, (∀ j, |c j| ≤ 1) ∧ Y = ∑ j, c j • Z j := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lieSubspace k r)
  obtain ⟨E, hE⟩ : ∃ E : Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool → Mx k r, ∀ x,
      E x = Matrix.of fun a b => if a = x.1 ∧ b = x.2.1 then (if x.2.2 then Complex.I else 1) else 0 :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool, inferInstance,
    fun x => ((Submodule.linearProjOfIsCompl (lieSubspace k r) q hq (E x) : lieSubspace k r) : Mx k r),
    fun x => (Submodule.linearProjOfIsCompl (lieSubspace k r) q hq (E x)).2, ?_⟩
  intro Y hY
  obtain ⟨c, hc⟩ : ∃ c : Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool → ℝ, ∀ x,
      c x = if x.2.2 then (Y x.1 x.2.1).im else (Y x.1 x.2.1).re := ⟨_, fun _ => rfl⟩
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨i, j, β⟩
    have h1 : ‖Y i j‖ ≤ 1 := hY.2 i j
    rw [hc]
    cases β
    · exact (Complex.abs_re_le_norm _).trans h1
    · exact (Complex.abs_im_le_norm _).trans h1
  · have hYmem : Y ∈ lieSubspace k r := hY.1
    have hdecomp : Y = ∑ x, c x • E x := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply]
      have hpair : ((a, b, true) : Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) ≠ (a, b, false) := by
        simp
      rw [← Finset.sum_subset (Finset.subset_univ {(a, b, true), (a, b, false)})]
      · rw [Finset.sum_pair hpair, hE, hE, hc, hc]
        simp only [Matrix.of_apply, and_self, if_true, Complex.real_smul, mul_one]
        simp only [Bool.false_eq_true, if_false, ite_true]
        linear_combination (-1 : ℂ) * Complex.re_add_im (Y a b)
      · rintro ⟨i, j, β⟩ _ hx
        rw [hE]
        simp only [Matrix.of_apply]
        have hne : ¬ (a = i ∧ b = j) := by
          rintro ⟨rfl, rfl⟩
          apply hx
          cases β <;> simp
        rw [if_neg hne, smul_zero]
    have hPY : ((Submodule.linearProjOfIsCompl (lieSubspace k r) q hq Y : lieSubspace k r) : Mx k r) = Y :=
      congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hq ⟨Y, hYmem⟩)
    calc Y = ((Submodule.linearProjOfIsCompl (lieSubspace k r) q hq Y : lieSubspace k r) : Mx k r) := hPY.symm
      _ = ((Submodule.linearProjOfIsCompl (lieSubspace k r) q hq (∑ x, c x • E x) : lieSubspace k r) :
            Mx k r) := by rw [← hdecomp]
      _ = ∑ x, c x • ((Submodule.linearProjOfIsCompl (lieSubspace k r) q hq (E x) : lieSubspace k r) :
            Mx k r) := by
          rw [map_sum, Submodule.coe_sum]
          simp only [map_smul, Submodule.coe_smul]
end Gp91.GlobalTheory.UnitBoxWords
