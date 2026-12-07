-- Prove2me | solution 2 for UpperTheory.V.UnitaryThreeInertia.gRep_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:52:59.00404+00:00
-- url     : https://prove2.me/submissions/c93024e5-32a2-4b5e-8858-4f49060d795a

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_05.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AdjointDiagonalRepPreservesWeightPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {k : Type} [CommRing k] {D : Type} [Group D]
theorem solution (η : D →* ℤˣ) (Ψ : D →* kˣ) (j : ℤ) (g : D) (X : Gb k j) :
    (gRep η Ψ j g X).val = adRep (r0 η Ψ) g X.val := by 
  rfl
