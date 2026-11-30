-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.exists_isFrobAtType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:11:29.374101+00:00
-- url     : https://prove2.me/submissions/f69283a3-8b3b-4308-87ba-d0f07e9337a9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
open Polynomial Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable (D : D7)
namespace GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
theorem _root_.solution (k : Fin 2) (v : D.nd.PlG k) : ∃ φ, IsFrobAtType D k v φ :=
  exists_isFrob (D.nd.plOm.2 _)
end GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
