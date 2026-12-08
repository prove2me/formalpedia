-- Prove2me | solution 3 for UpperTheory.V.KH.perm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:30.717589+00:00
-- url     : https://prove2.me/submissions/3d257be7-bbb5-4702-93ce-84260b0d1de8

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
theorem solution {G X : Type} [Group G] [MulAction G X] (g : G) (f : X →₀ ℤ) :
    perm G X g f = Finsupp.mapDomain (fun x : X => g • x) f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
