-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoSurjRootPf.loc_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:59.116694+00:00
-- url     : https://prove2.me/submissions/ca3db4d5-4962-40e2-bd40-dd6be3c72aaa

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjRootPf
namespace LateralTheory.EtaleFoundations.GenIsoSurjRootPf
theorem _root_.solution {U : Scheme.{0}} (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (hP : ∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g))
    (h : ∀ x : U, ∃ s : Γ(U, ⊤), x ∈ U.basicOpen s ∧ P _ (U.basicOpen s).ι) : Loc U P := by
  choose s hs hPs using h
  let S : Sieve U := { arrows := fun V g => P V g, downward_closed := fun hg k => hP _ _ _ k hg }
  refine ⟨S, Scheme.zariskiTopology_le_etaleTopology _ ?_, fun V g hg => hg⟩
  rw [Scheme.mem_grothendieckTopology_iff]
  refine ⟨U.openCoverOfIsOpenCover (fun x => U.basicOpen (s x)) ?_, ?_⟩
  · exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hs x⟩
  · rintro V g ⟨x⟩
    exact hPs x
end LateralTheory.EtaleFoundations.GenIsoSurjRootPf
