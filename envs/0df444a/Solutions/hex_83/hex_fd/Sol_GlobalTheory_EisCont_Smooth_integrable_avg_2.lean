-- Prove2me | solution 2 for GlobalTheory.EisCont.Smooth.integrable_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:15.767163+00:00
-- url     : https://prove2.me/submissions/96bccd92-3368-4f2a-b528-c5f5c59dfb1c

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_6a.hex_3d.Thm_GlobalTheory_EisCont_Smooth_IsBump_weight
import Theorems.hex_5c.hex_c0.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_Phi
import Theorems.hex_e5.hex_54.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_integral_comp
import Theorems.hex_6b.hex_41.Thm_CompanionTheory_D_gk_admitted_Gard_integral_mul_right_of_conj
import Theorems.hex_4d.hex_c3.Thm_CompanionTheory_D_gk_admitted_Gard_isCompact_mul_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_68.hex_12.Thm_GlobalTheory_Orb_HasOrbInt_smul
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {f : Matrix (Fin N) (Fin N) ℂ → ℝ} (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1)
include hι h1
variable [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
variable (hj : Continuous j) {ψ : G → ℂ}
include hj
namespace GlobalTheory.EisCont.Smooth
theorem _root_.solution (hf : IsBump f) (hψ : Continuous ψ) (g : G) :
    Integrable (fun y => f (ι y⁻¹ * 1) • ψ (g * j y)) μ :=
  let ⟨hw, hc⟩ := hf.weight hι h1 1
  (hw.smul (by fun_prop)).integrable_of_hasCompactSupport hc.smul_right
end GlobalTheory.EisCont.Smooth
