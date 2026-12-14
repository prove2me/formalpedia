-- Prove2me | solution 1 for GlobalTheory.T.free_and_rank_bound_integers
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:41:38.206293+00:00
-- url     : https://prove2.me/submissions/efa16ff4-255e-4b13-84fa-db7af6cd7073

import Mathlib
import Definitions.hex_ee.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegers
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeAndRankBoundIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem solution : ∀ (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (NumberField.RingOfIntegers E) X]
    [Module.Finite (NumberField.RingOfIntegers E) X] [Module.Projective (NumberField.RingOfIntegers E) X],
    Module.Free ℤ X ∧ Module.finrank ℤ X ≤ Module.finrank ℚ E * Module.finrank (NumberField.RingOfIntegers E) X := by
  intro E _ _ X _ _ _ _
  have h1 : Module.IsTorsionFree (NumberField.RingOfIntegers E) X := inferInstance
  have h2 : IsAddTorsionFree X := IsAddTorsionFree.of_isTorsionFree (NumberField.RingOfIntegers E) X
  have h3 : Module.Finite ℤ X := Module.Finite.trans (NumberField.RingOfIntegers E) X
  have h4 : Module.Free ℤ X := inferInstance
  refine ⟨h4, ?_⟩
  let f : X →ₗ[NumberField.RingOfIntegers E] (TensorProduct (NumberField.RingOfIntegers E) E X) :=
    TensorProduct.mk (NumberField.RingOfIntegers E) E X 1
  have hf : Function.Injective f := by
    have hl := Module.Flat.rTensor_preserves_injective_linearMap (M := X)
      (Algebra.linearMap (NumberField.RingOfIntegers E) E) (IsFractionRing.injective (NumberField.RingOfIntegers E) E)
    have he : (f : X → TensorProduct (NumberField.RingOfIntegers E) E X) =
        (LinearMap.rTensor X (Algebra.linearMap (NumberField.RingOfIntegers E) E)) ∘
          (TensorProduct.lid (NumberField.RingOfIntegers E) X).symm := by
      funext x
      show TensorProduct.tmul (NumberField.RingOfIntegers E) (1 : E) x =
        LinearMap.rTensor X (Algebra.linearMap (NumberField.RingOfIntegers E) E)
          ((TensorProduct.lid (NumberField.RingOfIntegers E) X).symm x)
      rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
    rw [he]
    exact hl.comp (TensorProduct.lid (NumberField.RingOfIntegers E) X).symm.injective
  have hbc : Module.finrank E (TensorProduct (NumberField.RingOfIntegers E) E X) =
      Module.finrank (NumberField.RingOfIntegers E) X :=
    (TensorProduct.isBaseChange (NumberField.RingOfIntegers E) X E).finrank_eq
  have : Module.Finite ℚ (TensorProduct (NumberField.RingOfIntegers E) E X) := Module.Finite.trans E _
  have htower : Module.finrank ℚ E * Module.finrank E (TensorProduct (NumberField.RingOfIntegers E) E X) =
      Module.finrank ℚ (TensorProduct (NumberField.RingOfIntegers E) E X) := Module.finrank_mul_finrank ℚ E _
  let b := Module.finBasis ℤ X
  have hli : LinearIndependent ℤ (fun i => f (b i)) :=
    b.linearIndependent.map' (f.restrictScalars ℤ) (LinearMap.ker_eq_bot.mpr hf)
  have hliQ : LinearIndependent ℚ (fun i => f (b i)) := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  have hcard := hliQ.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  rw [← hbc, htower]
  exact hcard
