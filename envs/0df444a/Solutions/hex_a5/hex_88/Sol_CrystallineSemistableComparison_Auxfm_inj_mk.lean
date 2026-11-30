-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.inj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:17.866781+00:00
-- url     : https://prove2.me/submissions/1a5197da-e3c7-490e-8ed8-97b06d46eda3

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
theorem _root_.solution {K : Cx.{w} R} {L : Cx.{w'} R} (φ : Cx.Hom K L (RingHom.id R)) (s : R) (n : ℕ)
    (h : ∀ x : K.X n, K.d n x = 0 → φ.f n x ∈ L.B n → s • x ∈ K.B n) : InjUpTo s (φ.mapH n) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K n).1 c
  have hb : L.d n (φ.f n x) = 0 := by rw [φ.comm, hx, map_zero]
  have hsx : K.d n (s • x) = 0 := by rw [map_smul, hx, smul_zero]
  rw [CrystallineSemistableComparison.P.mapH_cls φ n x hx hb] at hc
  rw [← (CrystallineSemistableComparison.P.cls_surj K n).2.2.2.2 s x hx hsx]
  exact ((CrystallineSemistableComparison.P.cls_surj K n).2.1 _ hsx).2 (h x hx (((CrystallineSemistableComparison.P.cls_surj L n).2.1 _ hb).1 hc))
end CrystallineSemistableComparison.Auxfm
