-- Prove2me | solution 1 for GlobalTheory.LieSkew.inner_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:46:08.145331+00:00
-- url     : https://prove2.me/submissions/f1a1ff55-be15-4bc5-a45a-30fbd0c66d22

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableConjMulTranslatePathStatement
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerRightRegularRepSubEqIntervalIntegralDerivatStatement
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ad.hex_8e.Thm_GlobalTheory_T_inner_rightRegularRep_sub_eq_intervalIntegral_derivative
import Theorems.hex_25.hex_2e.Thm_P2M_GlobalTheory_T_integrable_conj_mul_translate_path__58e5bf645f16


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Published
open GlobalTheory GlobalTheory.LieSkew
open GlobalTheory.ExpDeriv
namespace GlobalTheory.LieSkew
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] (c : ℝ → G), Continuous c → c 0 = 1 → ∀ {f f' : G → ℂ} (hf : MemL2Quotient Γ μ f) (hf' : MemL2Quotient Γ μ f'), Continuous f' → (∀ x t, HasDerivAt (fun s => f (x * c s)) (f' (x * c t)) t) → ∀ (H : L2 Γ μ) (t : ℝ), inner ℂ H (R Γ μ (c t) hf.toL2) - inner ℂ H hf.toL2 = ∫ s in (0 : ℝ)..t, inner ℂ H (R Γ μ (c s) hf'.toL2) := by
  intro G _ _ _ _ _ _ _ Γ _ μ _ _ _ c hc hc0 f f' hf hf' hcf' hd H t
  exact GlobalTheory.T.inner_rightRegularRep_sub_eq_intervalIntegral_derivative Γ μ c hc hc0 hf hf' hcf' hd H t (GlobalTheory.T.integrable_conj_mul_translate_path' Γ μ c hc hf' hcf' H t)
end GlobalTheory.LieSkew
