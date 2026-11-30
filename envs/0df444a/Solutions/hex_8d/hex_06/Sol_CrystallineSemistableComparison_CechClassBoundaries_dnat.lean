-- Prove2me | solution 1 for CrystallineSemistableComparison.CechClassBoundaries.dnat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:15.312347+00:00
-- url     : https://prove2.me/submissions/efc0b3da-cec4-42e5-9ad8-aac5ed3fb679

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
theorem _root_.solution {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} {K' : Cx.{t} R} {L' : Cx.{t'} R} {M' : Cx.{u} R}
    (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n))
    (f' : Cx.Hom K' L' (RingHom.id R)) (g' : Cx.Hom L' M' (RingHom.id R))
    (a : Cx.Hom K K' (RingHom.id R)) (b : Cx.Hom L L' (RingHom.id R)) (c : Cx.Hom M M' (RingHom.id R))
    (hab : ∀ n x, b.f n (f.f n x) = f'.f n (a.f n x)) (hbc : ∀ n x, c.f n (g.f n x) = g'.f n (b.f n x))
    (δ : ∀ n, M.H n →ₗ[R] K.H (n + 1)) (δ' : ∀ n, M'.H n →ₗ[R] K'.H (n + 1))
    (hδ : ∀ n (y : L.X n) (x : K.X (n + 1)) (hz : M.d n (g.f n y) = 0) (hx : K.d (n + 1) x = 0),
      f.f (n + 1) x = L.d n y → δ n (M.cls (g.f n y) hz) = K.cls x hx)
    (hδ' : ∀ n (y : L'.X n) (x : K'.X (n + 1)) (hz : M'.d n (g'.f n y) = 0) (hx : K'.d (n + 1) x = 0),
      f'.f (n + 1) x = L'.d n y → δ' n (M'.cls (g'.f n y) hz) = K'.cls x hx)
    (n : ℕ) (w : M.H n) : δ' n (c.mapH n w) = a.mapH (n + 1) (δ n w) := by
  obtain ⟨m, hm, rfl⟩ := clsSurj w
  obtain ⟨y, rfl⟩ := hg n m
  obtain ⟨x, hx⟩ := conn_ex f g hfg y hm
  have hxc := conn_cyc f hf y x hx
  rw [hδ n y x hm hxc hx, mapH_cls' a _ hxc (cyc a _ hxc)]
  have h2 : M'.d n (g'.f n (b.f n y)) = 0 := by rw [← hbc]; exact cyc c _ hm
  have e1 : c.mapH n (M.cls (g.f n y) hm) = M'.cls (g'.f n (b.f n y)) h2 := by
    rw [mapH_cls' c _ hm (cyc c _ hm), cls_eq, hbc, sub_self]
    exact zero_mem _
  rw [e1]
  exact hδ' n (b.f n y) (a.f (n + 1) x) h2 _ (by rw [← hab, hx, b.comm])
end CrystallineSemistableComparison.CechClassBoundaries
