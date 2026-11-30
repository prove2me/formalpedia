-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.ordW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:40:55.021545+00:00
-- url     : https://prove2.me/submissions/74bb32a6-a4ca-484f-827c-df0fca1830e9

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_1a.hex_f7.Thm_Formalism_MainNotions_G_Joints_nv_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (x : KK O) (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x * algebraMap O (KK O) b = algebraMap O (KK O) a) :
    ordW x = (((nv a : ℤ) - (nv b : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact ha ((map_eq_zero_iff _ (IsFractionRing.injective O (KK O))).1 h.symm)
  unfold ordW
  rw [if_neg hx]
  have h1 := Classical.choose_spec (IsLocalization.surj (nonZeroDivisors O) x)
  set ab := Classical.choose (IsLocalization.surj (nonZeroDivisors O) x) with hab
  have hb2 : (ab.2 : O) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have h2 : a * (ab.2 : O) = ab.1 * b := by
    apply IsFractionRing.injective O (KK O)
    rw [map_mul, map_mul, ← h, ← h1]; ring
  have ha1 : ab.1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact (mul_ne_zero ha hb2) h2
  have h3 : nv a + nv (ab.2 : O) = nv ab.1 + nv b := by
    rw [← nv_mul ha hb2, ← nv_mul ha1 hb, h2]
  show (((nv ab.1 : ℤ) - (nv (ab.2 : O) : ℤ) : ℤ) : WithTop ℤ) = _
  congr 1
  omega
end Formalism.MainNotions.G.Joints
