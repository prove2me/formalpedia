-- Prove2me | solution 1 for PositivityTheory.PRW.SatakeDual.isUnitarisable_locRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:08:41.641303+00:00
-- url     : https://prove2.me/submissions/44362706-d8ad-4172-90ee-7282fe069391

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_03.hex_4d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_CovolGL_finvol
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_CuspQuot_memL2_of_bound
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_latticeGL
import Theorems.hex_1d.hex_5b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_iff_isSqInt
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_DiscreteUnit_cornerGL_transInv
import Theorems.hex_70.hex_cb.Thm_GlobalTheory_DiscreteUnit_countable_latticeGL
import Theorems.hex_66.hex_46.Thm_GlobalTheory_DiscreteUnit_isUnitarisable_of_embedding
import Theorems.hex_13.hex_80.Thm_GlobalTheory_DiscreteUnit_modular_eq_one
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_b0.hex_c7.Thm_GlobalTheory_LevelUnimod_modular_eq_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.UnitaryBC
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.SatakeDual
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.PRW.SatakeDual
theorem _root_.solution (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : IsNormalised π)
    (w : HeightOneSpectrum (𝓞 E)) : GlobalTheory.LGrp.IsUnitarisable (π.locRep w) := by
  classical
  have := GlobalTheory.DiscreteUnit.countable_latticeGL (E := E) (N := a)
  have : Infinite (w.adicCompletion E) := .of_injective _ (algebraMap E _).injective
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (GA E a), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have := (GlobalTheory.CovolGL.finvol E a μ).1
  have hc : ∀ φ ∈ π.V, Continuous φ.1 := fun φ hφ =>
    GlobalTheory.CuspRep.ContAut.continuous_of_isOpen_stab E a φ (π.cusp φ hφ).1.level
  have hsq : ∀ φ ∈ π.V, IsSqInt φ.1 := fun φ hφ => by
    obtain ⟨C, hC⟩ := hB E a φ (π.cusp φ hφ) (fun t g => by rw [hπ φ hφ t g])
    have hl := GlobalTheory.CuspRep.CuspidalL2GL.leftInv_latticeGL (π.cusp φ hφ).1.left (hπ φ hφ)
    exact (GlobalTheory.CuspRep.CuspidalL2GL.memL2_iff_isSqInt (μ := μ) (hc φ hφ) (π.cusp φ hφ).1.left (hπ φ hφ)).1
      (GlobalTheory.CuspQuot.memL2_of_bound (μ := μ) (hc φ hφ) hl hC)
  refine GlobalTheory.DiscreteUnit.isUnitarisable_of_embedding (Γ := latticeGL E a) (π.locRep w)
    (fun g => finGL E a (locGL E a w g)) (fun g => ?_) ((Sm E a).subtype.comp π.V.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) (fun v => hc v.1 v.2)
    (fun v => GlobalTheory.CuspRep.CuspidalL2GL.leftInv_latticeGL (π.cusp v.1 v.2).1.left (hπ v.1 v.2))
    (fun v => (hsq v.1 v.2).2) fun h v g => rfl
  exact GlobalTheory.DiscreteUnit.modular_eq_one ((finGL E a).comp (locGL E a w))
    (fun g => (congrArg (finGL E a) (GlobalTheory.DiscreteUnit.cornerGL_transInv (sLoc E w) g)).trans
      (GlobalTheory.DiscreteUnit.cornerGL_transInv (sFin E) _)) g
end PositivityTheory.PRW.SatakeDual
