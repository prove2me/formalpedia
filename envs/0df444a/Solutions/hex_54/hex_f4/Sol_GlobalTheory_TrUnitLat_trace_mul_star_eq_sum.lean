-- Prove2me | solution 1 for GlobalTheory.TrUnitLat.trace_mul_star_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:55.137415+00:00
-- url     : https://prove2.me/submissions/b1a33166-6f37-4be2-9408-97b07ee0486e

import Mathlib
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_9c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometry
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open GlobalTheory GlobalTheory.TrUnitLat
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
theorem solution (z z' : Fld P) :
    ∑ i, ∑ j, σ ((powB P).repr z' i) * gramOne P i j * (powB P).repr z j =
      Algebra.trace E (Fld P) (z * star' P z') := by
  have hs : star' P z' = ∑ i, σ ((powB P).repr z' i) • star' P (powB P i) := by
    conv_lhs => rw [← (powB P).sum_repr z']
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Algebra.smul_def, map_mul, star'_algebraMap, ← Algebra.smul_def]
  rw [hs, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← (powB P).sum_repr z]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, gramOne, Matrix.of_apply]
  ring
