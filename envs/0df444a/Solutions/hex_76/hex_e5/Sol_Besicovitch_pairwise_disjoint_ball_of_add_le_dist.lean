-- Prove2me | solution 1 for Besicovitch.pairwise_disjoint_ball_of_add_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:35.717154+00:00
-- url     : https://prove2.me/submissions/e802430c-731e-42fc-ade2-97e0e75b527a

module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Definitions.hex_36.hex_0d.Def_Besicovitch_Geometry_BallUnion

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {X ι : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {support : Finset ι}
    (center : support → X) (radius : support → ℝ)
    (hsep : ∀ i j, i ≠ j → radius i + radius j ≤ dist (center i) (center j)) :
    Pairwise fun i j ↦
      Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j)) :=
  fun i j hij ↦ Metric.ball_disjoint_ball (hsep i j hij)
end Besicovitch
