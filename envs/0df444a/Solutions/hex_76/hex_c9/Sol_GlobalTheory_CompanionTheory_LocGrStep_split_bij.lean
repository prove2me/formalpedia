-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.split_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:16.50894+00:00
-- url     : https://prove2.me/submissions/01cc68e0-216c-48ee-b652-fe4514096f03

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
variable {j k : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution : Function.Bijective (Sum.elim (ia (j := k + 1) (d := d)) (ib (k := k))) := by
  constructor
  · rintro (I | I) (I' | I') h
    · have h' : ia I = ia I' := h
      exact congrArg Sum.inl (Subtype.ext (funext fun i => Fin.succ_injective _ (congrFun (congrArg Subtype.val h') i)))
    · have h' : ia I = ib I' := h
      exact absurd (congrFun (congrArg Subtype.val h') 0) (by simp [ia, ib])
    · have h' : ib I = ia I' := h
      exact absurd (congrFun (congrArg Subtype.val h') 0) (by
        simp only [ia, ib, Function.comp, Fin.cons_zero]
        exact (Fin.succ_ne_zero _).symm)
    · have h' : ib I = ib I' := h
      refine congrArg Sum.inr (Subtype.ext (funext fun i => Fin.succ_injective _ ?_))
      simpa [ib] using congrFun (congrArg Subtype.val h') i.succ
  · intro J
    by_cases h : J.1 0 = 0
    · have hn : ∀ i : Fin k, J.1 i.succ ≠ 0 := fun i e => by
        have := J.2 (Fin.succ_pos i)
        rw [h, e] at this
        exact lt_irrefl _ this
      refine ⟨Sum.inr ⟨fun i => (J.1 i.succ).pred (hn i), fun a b hab => ?_⟩, ?_⟩
      · exact Fin.pred_lt_pred_iff.2 (J.2 (Fin.succ_lt_succ_iff.2 hab))
      · refine Subtype.ext (funext fun i => ?_)
        induction i using Fin.cases with
        | zero => simpa [ib] using h.symm
        | succ i => simp [ib]
    · have hn : ∀ i : Fin (k + 1), J.1 i ≠ 0 := fun i e => by
        have h1 := J.2.monotone (Fin.zero_le i)
        rw [e] at h1
        exact h (Fin.le_zero_iff.1 h1)
      refine ⟨Sum.inl ⟨fun i => (J.1 i).pred (hn i), fun a b hab => ?_⟩, ?_⟩
      · exact Fin.pred_lt_pred_iff.2 (J.2 hab)
      · exact Subtype.ext (funext fun i => by simp [ia])
end GlobalTheory.CompanionTheory.LocGrStep
