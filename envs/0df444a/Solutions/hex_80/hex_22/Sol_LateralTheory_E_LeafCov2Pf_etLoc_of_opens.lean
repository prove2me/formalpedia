-- Prove2me | solution 1 for LateralTheory.E.LeafCov2Pf.etLoc_of_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:22.255018+00:00
-- url     : https://prove2.me/submissions/23405202-37d3-4ffb-8374-6e27e2892754

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_d4.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_EtLocOfOpens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov2Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafCov2Pf
theorem _root_.solution (T : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ T) → Prop)
    (hP : ∀ {V V' : Scheme.{0}} (j : V' ⟶ V) (k : V ⟶ T), P V k → P V' (j ≫ k))
    {s : Type} (O : s → T.Opens) (hO : TopologicalSpace.IsOpenCover O) (hι : ∀ i, P _ (O i).ι) :
    EtLoc T P := by
  refine ⟨Sieve.ofArrows _ (T.openCoverOfIsOpenCover O hO).f,
    Scheme.zariskiTopology_le_etaleTopology _ (Scheme.Cover.mem_grothendieckTopology _), ?_⟩
  rintro V k ⟨W', j, g, hg, rfl⟩
  cases hg with
  | mk i => exact hP _ _ (hι i)
end LateralTheory.E.LeafCov2Pf
