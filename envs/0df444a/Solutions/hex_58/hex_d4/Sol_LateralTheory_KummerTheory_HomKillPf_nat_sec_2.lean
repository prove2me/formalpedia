-- Prove2me | solution 2 for LateralTheory.KummerTheory.HomKillPf.nat_sec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:12:34.051324+00:00
-- url     : https://prove2.me/submissions/6629dcc6-2e46-40f4-91ab-f78137b0d5bd

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_40.hex_0d.Def_Development_EtaleCohomology_KummerTheory_HomKillPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.HomKillPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ] {S : Scheme.{0}}
theorem solution {F G : SlShv Λ S} (f : F ⟶ G) {U V : Over S} (g : V ⟶ U) (x : F.obj.obj (op U)) :
    (f.hom.app (op V)).hom ((F.obj.map g.op).hom x) = (G.obj.map g.op).hom ((f.hom.app (op U)).hom x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold f.hom.app; try unfold F.obj.map; try unfold g.op; first | rfl | ring | abel | norm_num | simp_all | grind)
