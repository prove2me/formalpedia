-- Prove2me | solution 2 for GroundTheory.Global.kerModRangeCongr_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:42:33.438631+00:00
-- url     : https://prove2.me/submissions/bf8f4a12-42fc-45e8-9b39-8096fd96d221

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.GroupCoh
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
theorem solution {fA gA : A →+ A} {fB gB : B →+ B} (e : A ≃+ B)
    (hf : ∀ a, e (fA a) = fB (e a)) (hg : ∀ a, e (gA a) = gB (e a)) (a : fA.ker) :
    kerModRangeCongr e hf hg (QuotientAddGroup.mk a : KerModRange fA gA) =
      QuotientAddGroup.mk (kerMap e.toAddMonoidHom hf a) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
