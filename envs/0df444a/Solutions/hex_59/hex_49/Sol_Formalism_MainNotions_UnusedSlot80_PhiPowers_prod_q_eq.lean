-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.PhiPowers.prod_q_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:02:05.562219+00:00
-- url     : https://prove2.me/submissions/5796c58e-c05e-476a-ad47-74dd7966e8e6

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Theorems.hex_67.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_eat_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.PhiPowers
theorem _root_.solution (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))) (k Gb : ℕ) :
    ∃ u : LetA O n, IsUnit u ∧ ∏ s ∈ Finset.range k, ((W.φA ^ s) W.q) ^ Gb =
      u * ∏ s ∈ Finset.range k, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ Gb := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.1
  rw [eat_eq] at hw
  refine ⟨∏ s ∈ Finset.range k, ((W.φA ^ s) (w : LetA O n)) ^ Gb, ?_, ?_⟩
  · exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun s _ => ((Units.isUnit w).map (W.φA ^ s)).pow Gb)
  · rw [hw, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_mul, mul_pow]
    rfl
end Formalism.MainNotions.UnusedSlot80.PhiPowers
