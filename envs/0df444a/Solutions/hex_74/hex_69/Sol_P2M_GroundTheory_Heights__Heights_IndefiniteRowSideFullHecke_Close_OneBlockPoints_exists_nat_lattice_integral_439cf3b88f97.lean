-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_lattice_integral_439cf3b88f97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:28.637726+00:00
-- url     : https://prove2.me/submissions/e7c1280d-638e-43ef-b3f3-baa368b0da0a

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_1f.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_nat_mul_isIntegral_fin_0c6fc3184b5f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution {m : ℕ} (L : Submodule (𝓞 K) (Fin m → K)) (hL : L.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ v ∈ L, ∀ j, IsIntegral ℤ ((D : K) * v j) := by
  obtain ⟨S, hS⟩ := hL
  obtain ⟨D, hD, hi⟩ := exists_nat_mul_isIntegral_fin (fun p : S × Fin m ↦ (p.1 : Fin m → K) p.2)
  refine ⟨D, hD, fun v hv ↦ ?_⟩
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem u hu => exact fun j ↦ hi (⟨u, hu⟩, j)
  | zero => intro j; simpa using (isIntegral_zero : IsIntegral ℤ (0 : K))
  | add a b _ _ ha hb => intro j; simpa [mul_add] using (ha j).add (hb j)
  | smul c a _ ha =>
    intro j
    have h := (RingOfIntegers.isIntegral_coe c).mul (ha j)
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm]
    exact h
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
