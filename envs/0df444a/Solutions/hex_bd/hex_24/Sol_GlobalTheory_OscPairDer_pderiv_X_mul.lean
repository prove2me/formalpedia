-- Prove2me | solution 1 for GlobalTheory.OscPairDer.pderiv_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:36:54.728184+00:00
-- url     : https://prove2.me/submissions/40863e6d-6fb8-4a47-be80-677fb136e8cc

import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquationsStatement
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInnerPolynomialMovingGaussian
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscPairDer
open MvPolynomial
variable {P Q : ℕ}
theorem _root_.solution (m l : Ix P Q) (f : MvPolynomial (Ix P Q) ℂ) :
    pderiv m (X l * f) = X l * pderiv m f + if m = l then f else 0  := by
  intros
  unfold Ix at *
  aesop (config := { terminal := true })

