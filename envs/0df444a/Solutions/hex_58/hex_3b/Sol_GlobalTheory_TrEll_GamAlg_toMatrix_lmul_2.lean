-- Prove2me | solution 2 for GlobalTheory.TrEll.GamAlg.toMatrix_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:04.803694+00:00
-- url     : https://prove2.me/submissions/f1e40b3f-c6a3-493a-bad5-9235d964d1a1

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_TrEll_GamAlg_bb_apply
import Theorems.hex_f8.hex_fa.Thm_GlobalTheory_TrEll_GamAlg_bb_repr
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
namespace GlobalTheory.TrEll.GamAlg
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι E (Fld P)) (y : Fld P) :
    LinearMap.toMatrix (bb P k b) (bb P k b) (Algebra.lmul (k ⊗[F] E) (k ⊗[F] Fld P) ((1 : k) ⊗ₜ[F] y)) =
      (Algebra.leftMulMatrix b y).map (inclR k) := by
  ext i j
  rw [LinearMap.toMatrix_apply, bb_repr, bb_apply]
  change crd P k b i (((1 : k) ⊗ₜ[F] y) * ((1 : k) ⊗ₜ[F] b j)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, crd_tmul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rfl
end GlobalTheory.TrEll.GamAlg
