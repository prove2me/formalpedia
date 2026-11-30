-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_bounds_of_four_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:07.229474+00:00
-- url     : https://prove2.me/submissions/715ad9b9-6d45-413e-bbcf-ab11e0bba900

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 C2 : ℝ) (hLow : LowestKTypeRightInvariant D Ch Cg) (ha : ShellMomentBound D Ch Cg Cq C1 C2)
    (hb : ShellEnergyBound D Ch Cg Cq C1) (hc : ShellLowestCoordinateBound D) (hd : ShellTailBound D Ch Cg Cq C1 C2) : SubmultiplicativeLocalNorm D Ch Cg Cq C1 C2 := by
  intro L lam0 ka b bv Bf μG μS νq P w j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rcases h10 with h10 | ⟨rfl, h10⟩
  · have H : CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w j := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨ha L lam0 ka b bv Bf μG μS νq P w j H, hb L lam0 ka b bv Bf μG μS νq P w j H, hc L,
      hd L lam0 ka b bv Bf μG μS νq P w j H⟩
  · obtain ⟨w0, hw0, hw0ne, hEq⟩ := hLow L lam0 ka b bv Bf μG μS νq P w ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h10 h11
    have H : CloudNodeShape D Ch Cg L lam0 ka b bv Bf μG μS νq P w0 0 := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hw0, hw0ne⟩
    refine ⟨fun q hq1 hq2 => ?_, fun hl q a ha' => ?_, hc L, fun q hq1 hq2 => ⟨fun a => ⟨?_, ?_⟩, fun lam' hlam' => ?_⟩⟩
    · exact (hEq (fun l => ENNReal.ofReal (l 0 ^ (2 * q)))
        ((measurable_pi_apply _).pow_const _).ennreal_ofReal).trans_le
        (ha L lam0 ka b bv Bf μG μS νq P w0 0 H q hq1 hq2)
    · exact (hEq (fun l => ENNReal.ofReal ((l ⟨a + 1, by omega⟩ / l ⟨a, by omega⟩) ^ (2 * q)))
        (((measurable_pi_apply (⟨a + 1, by omega⟩ : Fin (D.R.rS + 1))).div
          (measurable_pi_apply (⟨a, by omega⟩ : Fin (D.R.rS + 1)))).pow_const _).ennreal_ofReal).trans_le
        (hb L lam0 ka b bv Bf μG μS νq P w0 0 H hl q a ha')
    · exact (hEq (fun l => ENNReal.ofReal (l a ^ (2 * q)))
        ((measurable_pi_apply _).pow_const _).ennreal_ofReal).trans_le
        ((hd L lam0 ka b bv Bf μG μS νq P w0 0 H q hq1 hq2).1 a).1
    · exact (hEq (fun l => ENNReal.ofReal ((l a)⁻¹ ^ (2 * q)))
        ((measurable_pi_apply _).inv.pow_const _).ennreal_ofReal).trans_le
        ((hd L lam0 ka b bv Bf μG μS νq P w0 0 H q hq1 hq2).1 a).2
    · have hS : MeasurableSet {l : Fin (D.R.rS + 1) → ℝ | ∃ a : Fin (D.R.rS + 1),
          lam' * H1 D C2 b ka ≤ max (l a) (l a)⁻¹} := by
        rw [Set.ofPred_exists]
        exact MeasurableSet.iUnion fun a =>
          measurableSet_le measurable_const ((measurable_pi_apply a).max (measurable_pi_apply a).inv)
      exact (hEq (Set.indicator {l : Fin (D.R.rS + 1) → ℝ | ∃ a : Fin (D.R.rS + 1),
          lam' * H1 D C2 b ka ≤ max (l a) (l a)⁻¹} 1) (measurable_one.indicator hS)).trans_le
        ((hd L lam0 ka b bv Bf μG μS νq P w0 0 H q hq1 hq2).2 lam' hlam')
end Formalism.MainNotions.BesselShellMomentBounds
