-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.ev_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:39:24.764672+00:00
-- url     : https://prove2.me/submissions/774927a7-f6e3-4575-bfa2-af6cb17e32b9

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
import Theorems.hex_44.hex_3a.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_ev_add
import Theorems.hex_5c.hex_31.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_ev_zero
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (c : ZMod n) (ζ : LL) (Eπ : LetA O n) (h' : ℕ)
variable {W c ζ Eπ h'}
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → LetA O n) (i : ℤ) :
    ev W c ζ Eπ h' (∑ k ∈ s, a k) i = ∑ k ∈ s, ev W c ζ Eπ h' (a k) i := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, ev_zero]) ?_
  intro x s hx ih
  rw [Finset.sum_insert hx, Finset.sum_insert hx, ev_add, ih]
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
