-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.trBase_tmul_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:02:49.695472+00:00
-- url     : https://prove2.me/submissions/7bbff894-c29f-41b7-96d9-45c326b913d9

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k') {n : ℕ}
theorem solution (a : k') (z : k' ⊗[F] Fld P) :
    trBase P k' ((a ⊗ₜ 1) * z) = (a ⊗ₜ 1) * trBase P k' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul b l => simp [trBase, Algebra.TensorProduct.tmul_mul_tmul]
