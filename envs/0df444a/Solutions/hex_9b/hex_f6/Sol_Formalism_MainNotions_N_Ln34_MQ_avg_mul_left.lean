-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MQ.avg_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:36.289511+00:00
-- url     : https://prove2.me/submissions/6e2f372d-8de8-4546-b5a4-a0b5da2ba49a

import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_5b.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution (u : Oˣ) {y : LetA O n} (hy : y ∈ W.AΔ) (x : LetA O n) :
    avg W u (y * x) = y * avg W u x := by
  have hy' : ∀ δ ∈ W.DelF, W.γA δ y = y := hy
  have hs : ∑ δ ∈ W.DelF, W.γA δ (y * x) = y * ∑ δ ∈ W.DelF, W.γA δ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun δ hδ => by rw [map_mul, hy' δ hδ])
  unfold avg
  rw [hs, mul_smul_comm]
end Formalism.MainNotions.N.Ln34.MQ
