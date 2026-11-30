-- Prove2me | solution 1 for Formalism.L2.Th1.E.ptOf_add_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:08:42.819563+00:00
-- url     : https://prove2.me/submissions/5c055461-94ff-4e94-b4b6-d99f811b6d05

import Definitions.hex_dc.hex_5a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementA
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Theorems.hex_f7.hex_fb.Thm_Formalism_L2_Th1_E_AddThm_P_sub_ne
import Theorems.hex_23.hex_90.Thm_Formalism_L2_Th1_E_AddThm_P_add
import Theorems.hex_03.hex_26.Thm_Formalism_L2_Th1_E_AddThm_collinear
import Theorems.hex_d2.hex_7e.Thm_Formalism_L2_Th1_E_ptOf_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
variable [DecidableEq ℂ_[l]]
namespace Formalism.L2.Th1.E
theorem _root_.solution (s t : ℂ) (hs : s ∉ L.lattice) (ht : t ∉ L.lattice) (hp : s + t ∉ L.lattice)
    (hm : s - t ∉ L.lattice) : ptOf l L ι (s + t) = ptOf l L ι s + ptOf l L ι t := by
  have hne := AddThm.P_sub_ne L s t hs ht hp hm
  have hne' : ι (L.weierstrassP s) - ι (L.weierstrassP t) ≠ 0 := by
    rw [← map_sub]
    exact fun h => hne (ι.injective (h.trans (map_zero ι).symm))
  have hx : ι (L.weierstrassP s) ≠ ι (L.weierstrassP t) := sub_ne_zero.1 hne'
  have hX := congrArg ι (AddThm.P_add L s t hs ht hp hm)
  have hY := congrArg ι (AddThm.collinear L s t hs ht hp)
  simp only [map_pow, map_sub, map_mul, map_add, map_neg, map_div₀, map_ofNat] at hX hY
  rw [ptOf_some l L ι s hs, ptOf_some l L ι t ht, ptOf_some l L ι _ hp,
    WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have e1 : ι (L.weierstrassP (s + t)) =
      (curveL l L ι).toAffine.addX (ι (L.weierstrassP s)) (ι (L.weierstrassP t))
        ((curveL l L ι).toAffine.slope (ι (L.weierstrassP s)) (ι (L.weierstrassP t))
          (ι (L.derivWeierstrassP s) / 2) (ι (L.derivWeierstrassP t) / 2)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, hX]
    simp only [WeierstrassCurve.Affine.addX, curveL, A.shortW]
    field_simp
    ring
  have e2 : ι (L.derivWeierstrassP (s + t)) / 2 =
      (curveL l L ι).toAffine.addY (ι (L.weierstrassP s)) (ι (L.weierstrassP t))
        (ι (L.derivWeierstrassP s) / 2)
        ((curveL l L ι).toAffine.slope (ι (L.weierstrassP s)) (ι (L.weierstrassP t))
          (ι (L.derivWeierstrassP s) / 2) (ι (L.derivWeierstrassP t) / 2)) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← e1,
      WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [WeierstrassCurve.Affine.negY, curveL, A.shortW]
    field_simp
    linear_combination hY
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨e1, e2⟩
end Formalism.L2.Th1.E
