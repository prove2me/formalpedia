-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.surj_get
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:47:58.212816+00:00
-- url     : https://prove2.me/submissions/e6eb5e33-3e42-489f-8037-217d973af422

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R)) (s : R) (q : ℕ)
    (h : SurjUpTo s (φ.mapH q)) (y : L.X q) (hy : L.d q y = 0) :
    ∃ x, K.d q x = 0 ∧ φ.f q x - s • y ∈ L.B q := by
  obtain ⟨c, hc⟩ := h (L.cls y hy)
  obtain ⟨x, hx, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K q).1 c
  have hb : L.d q (φ.f q x) = 0 := by rw [φ.comm, hx, map_zero]
  have hsy : L.d q (s • y) = 0 := by rw [map_smul, hy, smul_zero]
  refine ⟨x, hx, ?_⟩
  rw [CrystallineSemistableComparison.P.mapH_cls φ q x hx hb, ← (CrystallineSemistableComparison.P.cls_surj L q).2.2.2.2 s y hy hsy] at hc
  exact ((CrystallineSemistableComparison.P.cls_surj L q).2.2.1 _ _ hb hsy).1 hc
end CrystallineSemistableComparison.Auxfm
