-- Prove2me | solution 1 for GlobalTheory.ThKTorusBound.family_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:12.268531+00:00
-- url     : https://prove2.me/submissions/2bfb771b-7ad8-4314-8ef6-8957a25d9195

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_12.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwine
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBound
import Definitions.hex_db.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPointwiseArchimedeanDecayBound
import Definitions.hex_1a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportDenom
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCharacterTrivialOnSmallIdeles
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLevelConductorCompatible
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsDifferBySymplecticMatrix
import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinearStatement
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationCompactSetBound
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_8f.Thm_GlobalTheory_schwartz_family_uniform_bound
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory.ThetaDenom
open GlobalTheory GlobalTheory.ThKTorusBound
open scoped Classical
namespace GlobalTheory.ThKTorusBound
theorem _root_.solution (F : Type) [Field F] [NumberField F] (κ ι : Type) [Fintype κ] (T : ι → SInf F κ →L[ℂ] ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hT : ∀ f, ∃ (N : ℕ) (C : ℝ), ∀ i, ‖T i f‖ ≤ C * w i ^ N) :
    ∃ (N : ℕ) (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ i f, ‖T i f‖ ≤ C * semK κ k f * w i ^ N := by
  obtain ⟨N, C, s, hs⟩ := GlobalTheory.schwartz_family_uniform_bound (κ → mixedEmbedding.mixedSpace F) ι T w hw hT
  set k := s.sup (fun x : ℕ × ℕ => max x.1 x.2)
  have hsub : s ⊆ Finset.Iic (k, k) := fun x hx => Finset.mem_Iic.2
    ⟨le_trans (le_max_left _ _) (Finset.le_sup (f := fun x : ℕ × ℕ => max x.1 x.2) hx),
     le_trans (le_max_right _ _) (Finset.le_sup (f := fun x : ℕ × ℕ => max x.1 x.2) hx)⟩
  refine ⟨N, max C 0, k, le_max_right _ _, fun i f => (hs i f).trans ?_⟩
  have h3 : (s.sup (schwartzSeminormFamily ℂ (κ → mixedEmbedding.mixedSpace F) ℂ)) f ≤ semK κ k f :=
    Seminorm.le_def.mp (Finset.sup_mono hsub) f
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) h3 (apply_nonneg _ _) (le_max_right _ _))
    (pow_nonneg (hw i) _)
end GlobalTheory.ThKTorusBound
