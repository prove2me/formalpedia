-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResSecPf.exact_loc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:41.449492+00:00
-- url     : https://prove2.me/submissions/84fceab5-167d-47ba-b56c-e32bbe617416

import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Definitions.hex_bd.hex_68.Def_Development_EtaleCohomology_TateTwists_ExactLocPf
import Theorems.hex_f3.hex_42.Thm_LateralTheory_EtaleFoundations_ExactLocPf_kernel_lift_sec
import Theorems.hex_c0.hex_a8.Thm_LateralTheory_EtaleFoundations_ExactLocPf_epi_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.EtaleFoundations.ExactLocPf
namespace LateralTheory.EtaleFoundations.ResSecPf
theorem _root_.solution : LateralTheory.EtaleFoundations.ResSecPf.exact_loc := by
  intro R _ S hS U b hb
  obtain ⟨k, hk⟩ := kernel_lift_sec S U b hb
  let p := kernel.lift S.g S.f S.zero
  have : Epi p := epi_lift S hS
  have hls : Sheaf.IsLocallySurjective p := (Sheaf.isLocallySurjective_iff_epi' (φ := p)).2 this
  refine ⟨Presheaf.imageSieve p.hom k, Presheaf.imageSieve_mem Scheme.etaleTopology p.hom (U := op U) k, ?_⟩
  rintro V g ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have e1 : S.f = p ≫ kernel.ι S.g := (kernel.lift_ι _ _ _).symm
  have e2 : Sec.map S.f a = Sec.map (kernel.ι S.g) (Sec.map p a) := by
    rw [e1]; rfl
  rw [e2, ← hk]
  change Sec.map (kernel.ι S.g) ((p.hom.app _).hom a) = _
  have ha' : (p.hom.app (op V)).hom a = ((kernel S.g).obj.map g.op).hom k := ha
  rw [ha']
  exact congrArg (fun f => f.hom k) ((kernel.ι S.g).hom.naturality g.op)
end LateralTheory.EtaleFoundations.ResSecPf
