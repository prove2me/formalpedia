-- Prove2me | solution 1 for CrystallineSemistableComparison.CechClassBoundaries.sqH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:36.016425+00:00
-- url     : https://prove2.me/submissions/30161ea4-bee0-4fa9-9271-8054ac40dbdc

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc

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
open CrystallineSemistableComparison.CechClassBoundaries
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.CechClassBoundaries
theorem _root_.solution {A : Cx.{w} R} {B : Cx.{w'} R} {C : Cx.{w''} R} {D : Cx.{t} R}
    (φ : Cx.Hom A B (RingHom.id R)) (ψ : Cx.Hom B D (RingHom.id R)) (φ' : Cx.Hom A C (RingHom.id R))
    (ψ' : Cx.Hom C D (RingHom.id R)) (h : ∀ n x, ψ.f n (φ.f n x) = ψ'.f n (φ'.f n x)) (n : ℕ) (z : A.H n) :
    ψ.mapH n (φ.mapH n z) = ψ'.mapH n (φ'.mapH n z) := by
  obtain ⟨x, hx, rfl⟩ := clsSurj z
  rw [mapH_cls' φ _ hx (cyc φ _ hx), mapH_cls' ψ _ _ (cyc ψ _ (cyc φ _ hx)),
    mapH_cls' φ' _ hx (cyc φ' _ hx), mapH_cls' ψ' _ _ (cyc ψ' _ (cyc φ' _ hx)), cls_eq, h, sub_self]
  exact zero_mem _
end CrystallineSemistableComparison.CechClassBoundaries
