-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.conn_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:15.05166+00:00
-- url     : https://prove2.me/submissions/9322ed26-f3a8-41fa-b507-55d359eb25f2

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf
import Theorems.hex_2c.hex_19.Thm_LateralTheory_KummerTheory_DeltaPf_res_add
import Theorems.hex_d7.hex_ff.Thm_LateralTheory_KummerTheory_DeltaPf_smap_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
variable {F : Shv R} {W U V X : Scheme.{0}} {a : W ⟶ U} {b : W ⟶ V} {f : U ⟶ X} {g : V ⟶ X} {n : ℤ}
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution (hD : Dict) {w w' x x'} (h1 : Conn F a f g n w x) (h2 : Conn F a f g n w' x') :
    Conn F a f g n (w + w') (x + x') := by
  obtain ⟨s, z, hs, hz, e1, e2⟩ := h1
  obtain ⟨s', z', hs', hz', e1', e2'⟩ := h2
  refine ⟨s + s', z + z', ?_, ((hD R _ X (n + 1)).2.2.2.1 _ _ _ _ hz hz').1, ?_, ?_⟩
  · rw [res_add]; exact ((hD R _ W n).2.2.2.1 _ _ _ _ hs hs').1
  · rw [res_add, smap_add, e1, e1']
  · rw [res_add, e2, e2', add_zero]
end LateralTheory.KummerTheory.DeltaPf
