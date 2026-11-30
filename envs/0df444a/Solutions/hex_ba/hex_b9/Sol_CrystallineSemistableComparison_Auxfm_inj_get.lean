-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.inj_get
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:49:25.984138+00:00
-- url     : https://prove2.me/submissions/26250406-6a68-441f-b33e-4b50d1fd4c26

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
    (h : InjUpTo s (φ.mapH q)) (x : K.X q) (hx : K.d q x = 0) (hb : φ.f q x ∈ L.B q) :
    s • x ∈ K.B q := by
  have hb' : L.d q (φ.f q x) = 0 := by rw [φ.comm, hx, map_zero]
  have h0 : φ.mapH q (K.cls x hx) = 0 := by
    rw [CrystallineSemistableComparison.P.mapH_cls φ q x hx hb']; exact ((CrystallineSemistableComparison.P.cls_surj L q).2.1 _ hb').2 hb
  have hsx : K.d q (s • x) = 0 := by rw [map_smul, hx, smul_zero]
  have := h _ h0
  rw [← (CrystallineSemistableComparison.P.cls_surj K q).2.2.2.2 s x hx hsx] at this
  exact ((CrystallineSemistableComparison.P.cls_surj K q).2.1 _ hsx).1 this
end CrystallineSemistableComparison.Auxfm
