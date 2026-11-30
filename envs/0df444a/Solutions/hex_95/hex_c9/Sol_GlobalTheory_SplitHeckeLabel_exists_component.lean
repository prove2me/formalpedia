-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.exists_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:11.998294+00:00
-- url     : https://prove2.me/submissions/8268be5f-8f62-4821-b1cd-bf27ee21da8a

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Theorems.hex_bb.hex_38.Thm_GlobalTheory_SplitHeckeLabel_af_ext
import Theorems.hex_f9.hex_2d.Thm_GlobalTheory_SplitHeckeLabel_trace_tensor
import Theorems.hex_68.hex_60.Thm_GlobalTheory_SplitHeckeLabel_trace_mem_intAf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" F => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F
namespace GlobalTheory.SplitHeckeLabel
theorem _root_.solution (h2 : Module.finrank F E = 2)
    (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) (hf : ∀ e, σ e = e → ∃ f, algebraMap F E f = e)
    (v : HeightOneSpectrum (𝓞 F)) (e : (𝔸 F) ⊗[F] E) (α : 𝔸 F) (h1 : e * e = e) (h0 : e * sigR (𝔸 F) σ e = 0)
    (hs : e + sigR (𝔸 F) σ e = algebraMap (𝔸 F) _ α) (hv : evalV F v α = 1)
    (hw : ∀ w, w ≠ v → evalV F w α = 0) :
    ∃ φ : (𝔸 F) ⊗[F] E →+* Fv F v, (∀ x y, e * x = e * y ↔ φ x = φ y) ∧
      (∀ a : 𝔸 F, φ (algebraMap (𝔸 F) _ a) = evalV F v a) ∧
      ∀ x, e * x ∈ intA F E → φ x ∈ v.adicCompletionIntegers F := by
  set c := sigR (𝔸 F) σ with hc
  set tr := Algebra.trace (𝔸 F) ((𝔸 F) ⊗[F] E) with htr
  have inj : Function.Injective (algebraMap (𝔸 F) ((𝔸 F) ⊗[F] E)) :=
    Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F E).injective
  have ht : ∀ x, algebraMap (𝔸 F) _ (tr (e * x)) = e * x + c e * c x := fun x => by
    rw [htr, trace_tensor h2 σ hσ hf, map_mul]
  have hcc : c e * c e = c e := by rw [← map_mul, h1]
  have hca : ∀ a : 𝔸 F, c (algebraMap (𝔸 F) _ a) = algebraMap (𝔸 F) _ a := fun a => by
    change a ⊗ₜ[F] σ 1 = a ⊗ₜ[F] 1
    rw [map_one]
  have halg : ∀ a : 𝔸 F, tr (e * algebraMap (𝔸 F) _ a) = α * a := fun a => inj (by
    rw [ht, hca, map_mul, ← hs, add_mul])
  have hsupp : ∀ x, tr (e * x) = α * tr (e * x) := fun x => inj (by
    rw [RingHom.map_mul, ht, ← hs]
    linear_combination (-x) * h1 - (c x) * hcc - (x + c x) * h0)
  let φ : (𝔸 F) ⊗[F] E →+* Fv F v :=
    { toFun := fun x => evalV F v (tr (e * x))
      map_one' := by
        have := halg 1
        rw [map_one] at this
        rw [this, mul_one, hv]
      map_mul' := fun x y => by
        rw [← map_mul]
        congr 1
        apply inj
        rw [RingHom.map_mul, ht, ht, ht, map_mul]
        linear_combination (-(x * y)) * h1 - (c x * c y) * hcc - (x * c y + c x * y) * h0
      map_zero' := by rw [mul_zero, map_zero, map_zero]
      map_add' := fun x y => by rw [mul_add, map_add, map_add] }
  refine ⟨φ, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun a => ?_, fun x hx => trace_mem_intAf hx v⟩
  · change evalV F v (tr (e * x)) = evalV F v (tr (e * y))
    rw [h]
  · have h3 : tr (e * x) = tr (e * y) := af_ext fun w => by
      by_cases hwv : w = v
      · subst hwv; exact h
      · rw [hsupp x, hsupp y, map_mul (evalV F w), map_mul (evalV F w), hw w hwv, zero_mul, zero_mul]
    have h4 := (ht x).symm.trans ((congrArg _ h3).trans (ht y))
    linear_combination e * h4 - (x - y) * h1 - (c x - c y) * h0
  · change evalV F v (tr (e * _)) = _
    rw [halg, map_mul, hv, one_mul]
end GlobalTheory.SplitHeckeLabel
