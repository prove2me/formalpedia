-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.DegDual.isLatOf_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:34.806132+00:00
-- url     : https://prove2.me/submissions/0614dc99-682c-494e-aff1-ecbb6ee10b1d

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegDual
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K)
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
namespace GlobalTheory.CompanionTheory.Ar.Crv.DegDual
theorem _root_.solution (L : C.I → AddSubgroup V) (B : V →ₗ[K] V' →ₗ[K] K) (i : C.I) {n : ℕ}
    (b : Basis (Fin n) K V) (b' : Basis (Fin n) K V')
    (hb : ∀ y q, b'.repr y q = B (b q) y) (h : IsLatOf C i b (L i)) :
    IsLatOf C i b' (dualLat C L B i) := by
  intro y
  change (∀ x ∈ L i, C.v i (B x y) ≤ 1) ↔ _
  constructor
  · intro hy q
    rw [hb]
    refine hy _ ((h _).2 fun p => ?_)
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · intro hy x hx
    have hx' := (h x).1 hx
    rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
    refine (C.v i).map_sum_le fun q _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, ← hb]
    exact mul_le_one' (hx' q) (hy q)
end GlobalTheory.CompanionTheory.Ar.Crv.DegDual
