-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CasimirDS.cas_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:51.242136+00:00
-- url     : https://prove2.me/submissions/fc45ea10-d9f6-41fc-b8b1-555cf77178bd

import Mathlib
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Theorems.hex_e0.hex_a0.Thm_GlobalTheory_CompanionTheory_CasimirDS_qdet_smooth
import Theorems.hex_1e.hex_47.Thm_GlobalTheory_CompanionTheory_CasimirDS_isE_one
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_ad.hex_cc.Thm_GlobalTheory_CapelliSmooth_qdet_smooth
import Theorems.hex_bb.hex_cd.Thm_GlobalTheory_T_casimir_scalar_of_capelliDeterminant_eigenvalue
import Theorems.hex_4b.hex_57.Thm_GlobalTheory_T_derivedAction_expand_matrixUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CasimirDS
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.CasimirDS
theorem _root_.solution (hC : PI.DSInfCharCap.DSInfCharCap) {ε : Fin (2 * r + k + 1) → Bool}
    {μ : Fin (2 * r + k + 1) → ℝ} (U : URep k r) (hk : 1 ≤ k) (hU : U.R.IsDS ε μ) (w : U.R.smSub) :
    (∑ a, ∑ b, U.dC (Matrix.single a b 1) * U.dC (Matrix.single b a 1)) w = (casG μ : ℂ) • w :=
  GlobalTheory.T.casimir_scalar_of_capelliDeterminant_eigenvalue U.R.smSub (2 * r + k + 1) (fun a b => U.dC (Matrix.single a b 1)) μ (by omega)
    (GlobalTheory.T.derivedAction_expand_matrixUnits CompanionTheory.D.gk.admitted.k_finite_smooth k r ε μ U.R hU 1 _ isUnit_one (isE_one U)).1
    (qdet_smooth hC k r ε μ U.R hU 1 _ isUnit_one (isE_one U)) w
end GlobalTheory.CompanionTheory.CasimirDS
