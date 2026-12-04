-- Prove2me | solution 1 for GlobalTheory.Vert.chiLenPic_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:52:19.612952+00:00
-- url     : https://prove2.me/submissions/f3c47437-80ff-4bf9-bc82-a816eebb9b47

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable (F)
namespace GlobalTheory.Vert
theorem _root_.solution (hM : M.IsLB) (c : Pic X) :
    chiLenPic R (twist F M) c = chiLenPic R F (cls M hM + c) := by
  obtain ⟨N, hN, rfl⟩ := cls_surj c
  exact (nonempty_twist_twist_iso_of_cls_eq F hM hN (isLB_tens hM hN) rfl).elim (chiLen_congr R)
end GlobalTheory.Vert
