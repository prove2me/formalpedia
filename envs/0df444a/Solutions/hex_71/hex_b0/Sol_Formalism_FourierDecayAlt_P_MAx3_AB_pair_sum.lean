-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.pair_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:33:00.59836+00:00
-- url     : https://prove2.me/submissions/f6cf1bb2-644c-4330-ad1d-7f44554ee72b

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_6a.hex_e3.Thm_Formalism_FourierDecayAlt_P_MAx3_G_sum_iota
import Theorems.hex_f6.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {N : ℕ} (j : M.Ty P → SmQ P.r P.TT) (F Gf : Qp P.r P.TT → Iota P N → ℂ) (U V : Ix (Fin N) → A P (DQ P))
    (hF : ∀ ω e π, F ω (iotaOf P N e π) = evQ P (actA P (U e) j π) ω)
    (hG : ∀ ω e π, Gf ω (iotaOf P N e π) = evQ P (actA P (V e) j π) ω)
    (hint : ∀ e π, Integrable (fun q => evQ P (actA P (U e) j π) q * conj (evQ P (actA P (V e) j π) q)) (mu0 P.r P.TT)) :
    ∫ ω, ∑ i, F ω i * conj (Gf ω i) ∂(mu0 P.r P.TT) = ∑ e, ipA P (actA P (U e) j) (actA P (V e) j) := by
  have hpt : ∀ ω, ∑ i, F ω i * conj (Gf ω i) =
      ∑ e, ∑ π, evQ P (actA P (U e) j π) ω * conj (evQ P (actA P (V e) j π) ω) := by
    intro ω
    rw [← Formalism.FourierDecayAlt.P.MAx3.G.sum_iota P (fun e π => evQ P (actA P (U e) j π) ω * conj (evQ P (actA P (V e) j π) ω))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hF, ← hG, Formalism.FourierDecayAlt.P.MAx3.G.iotaOf_ixOf]
  simp_rw [hpt]
  rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun π _ => hint e π]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finset_sum _ fun π _ => hint e π, AD.ipA_eq]
end Formalism.FourierDecayAlt.P.MAx3.AB
