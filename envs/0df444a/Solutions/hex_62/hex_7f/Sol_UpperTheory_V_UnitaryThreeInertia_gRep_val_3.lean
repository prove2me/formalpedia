-- Prove2me | solution 3 for UpperTheory.V.UnitaryThreeInertia.gRep_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:32.124755+00:00
-- url     : https://prove2.me/submissions/962ca9ae-10ea-473c-b761-7076d5a995af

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold gRep; try unfold val; try unfold adRep; first | rfl | simp_all | ring | omega | grind | aesop)
