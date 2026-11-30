-- Prove2me | solution 1 for GlobalTheory.RegSS.productUnitBounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:08:12.425963+00:00
-- url     : https://prove2.me/submissions/ab70ac3f-336e-438c-a280-f2b2c27424b2

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_b0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitTranslateBoundedOfFactors
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_RegSS_unitBounded_of_split
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS
namespace GlobalTheory.RegSS
theorem _root_.solution (hL : TensorLattice) : ProductUnitBounded := by
  classical
  intro F E _ _ _ _ _ σ P _ _ _ k K _ _ ⟨e⟩ h
  let q (i : Fin k) : P →ₐ[F] K i := (Pi.evalAlgHom F K i).comp (e : P →ₐ[F] ∀ i, K i)
  let t (i : Fin k) : K i →ₗ[F] P := e.symm.toLinearMap ∘ₗ LinearMap.single F K i
  have hq : ∀ i x, q i x = e x i := fun _ _ => rfl
  have ht : ∀ i x, t i x = e.symm (Pi.single i x) := fun _ _ => rfl
  have h1 : ∀ x, ∑ i, t i (q i x) = x := fun x => by
    simp only [hq, ht, ← map_sum, Finset.univ_sum_single, AlgEquiv.symm_apply_apply]
  have h2 : ∀ i x y, t i (q i x * y) = x * t i y := fun i x y => by
    apply e.injective
    simp only [hq, ht, map_mul, AlgEquiv.apply_symm_apply]
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine unitBounded_of_split hL (tConj P σ) (fun i => K i ⊗[F] E) (fun i => tConj (K i) σ)
    (fun i => Algebra.TensorProduct.map (q i) (AlgHom.id F E))
    (fun i => LinearMap.rTensor E (t i)) ?_ ?_ ?_ ?_ h
  · intro x
    induction x with
    | zero => simp
    | tmul a b => simp [← TensorProduct.sum_tmul, h1]
    | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  · intro i x y
    induction x with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | tmul a b =>
      induction y with
      | zero => simp
      | add c d hc hd => simp only [map_add, mul_add, hc, hd]
      | tmul c d => simp [h2]
  · intro b j
    rw [map_sum, Finset.sum_eq_single j]
    · generalize b j = y
      induction y with
      | zero => simp
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul c d => simp [hq, ht]
    · intro i _ hi
      generalize b i = y
      induction y with
      | zero => simp
      | add c d hc hd => simp only [map_add, hc, hd, add_zero]
      | tmul c d => simp [hq, ht, hi.symm]
    · simp
  · intro i x
    induction x with
    | zero => simp
    | tmul a b => simp [tConj]
    | add a b ha hb => simp only [map_add, ha, hb]
end GlobalTheory.RegSS
