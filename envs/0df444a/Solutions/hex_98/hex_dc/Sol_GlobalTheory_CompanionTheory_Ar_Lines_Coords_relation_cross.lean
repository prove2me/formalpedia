-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Coords.relation_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:35.240867+00:00
-- url     : https://prove2.me/submissions/8cc7656d-56a4-4d13-b007-3480ac232c94

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_ef.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Coords
variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Coords
theorem _root_.solution {i : ℕ} {f : Fin i → M} (hf : LinearIndependent R f) {x : M}
    {D D' : R} {a a' : Fin i → R} (h : D • x = ∑ j, a j • f j)
    (h' : D' • x = ∑ j, a' j • f j) (j : Fin i) : D' * a j = D * a' j := by
  have key : ∑ j, (D' * a j - D * a' j) • f j = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← h, ← h']
    rw [smul_comm D' D x, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hf _ key j)
end GlobalTheory.CompanionTheory.Ar.Lines.Coords
