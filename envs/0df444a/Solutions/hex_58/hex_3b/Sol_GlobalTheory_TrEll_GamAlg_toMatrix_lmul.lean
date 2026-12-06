-- Prove2me | solution 1 for GlobalTheory.TrEll.GamAlg.toMatrix_lmul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:27:28.746279+00:00
-- url     : https://prove2.me/submissions/f2edaec6-13c8-470e-867e-7ccef378e8c1

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_TrEll_GamAlg_bb_apply
import Theorems.hex_f8.hex_fa.Thm_GlobalTheory_TrEll_GamAlg_bb_repr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Base
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι E (Fld P))
end Base
end GlobalTheory.TrEll.GamAlg
end
end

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
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι E (Fld P)) (y : Fld P) :
    LinearMap.toMatrix (bb P k b) (bb P k b) (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P) ((1 : k) ⊗ₜ[F] y)) =
      (Algebra.leftMulMatrix b y).map (inclR k) := by
  ext i j
  rw [LinearMap.toMatrix_apply, bb_repr, bb_apply]
  change crd P k b i (((1 : k) ⊗ₜ[F] y) * ((1 : k) ⊗ₜ[F] b j)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, crd_tmul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rfl
