-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.pc_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:50:44.125546+00:00
-- url     : https://prove2.me/submissions/b1d46196-6fc4-44a9-a9b2-358873feb34d

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_be.hex_3d.Thm_LateralTheory_CohomologicalPurity_Cl_Hs_pull_id
import Theorems.hex_4f.hex_be.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_pc_le__07db475ebabf
import Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (p : Pc U) (n i : ℤ) :
    Function.Bijective (Hs.pull q (opnMap p.j.isoOpensRange.hom p.V _ (pc_le p)) n i) := by
  refine ⟨Function.LeftInverse.injective (g := Hs.pull q (opnMap p.j.isoOpensRange.inv _ _ (pc_le' p)) n i) ?_,
    Function.RightInverse.surjective (g := Hs.pull q (opnMap p.j.isoOpensRange.inv _ _ (pc_le' p)) n i) ?_⟩
  · intro c
    exact (pull_pull _ _ p.j.isoOpensRange.inv_hom_id _ _ _ _ _ (fun _ hy => hy) n i c).trans (Hs_pull_id q _ _ n i c)
  · intro c
    exact (pull_pull _ _ p.j.isoOpensRange.hom_inv_id _ _ _ _ _ (fun _ hy => hy) n i c).trans (Hs_pull_id q _ _ n i c)
end LateralTheory.CohomologicalPurity.Cl
