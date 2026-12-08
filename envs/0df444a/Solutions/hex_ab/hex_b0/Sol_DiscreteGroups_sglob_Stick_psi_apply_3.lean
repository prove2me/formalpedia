-- Prove2me | solution 3 for DiscreteGroups.sglob.Stick.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:10:17.12657+00:00
-- url     : https://prove2.me/submissions/ca727d0f-709e-4708-ba50-6069cff41664

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
theorem solution (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra (ZMod p) k] {A : Type*}
    [CommRing A] (ζ : A) (hζ : ζ ^ p = 1) (x : k) :
    psi p k ζ hζ x = ζ ^ (Algebra.trace (ZMod p) k x).val := by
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
  | (try unfold psi; try unfold Algebra.trace; try unfold ZMod; first | rfl | simp_all | ring | omega | grind | aesop)
