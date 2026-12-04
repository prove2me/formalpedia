-- Prove2me | solution 1 for SigmoidWire.theorem_4_4_gap
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:06:52.651117+00:00
-- url     : https://prove2.me/submissions/205a31f6-0698-4031-9077-b7b89d8ceb09

import Mathlib
import Definitions.hex_ef.hex_27.Def_SigmoidWire_Circuit
import Definitions.hex_c7.hex_7f.Def_SigmoidWire_ComputesSep

open SigmoidWire

namespace SigmoidWireAux

theorem eval_eq {n : ℕ} (C : Circuit n) (σ : ℝ → ℝ) (x : Fin n → Bool) :
    C.eval σ x = σ (C.outPre σ x) := by
  unfold Circuit.eval Circuit.outPre Circuit.pre
  rw [Circuit.gateVal]

end SigmoidWireAux

theorem solution (σ : ℝ → ℝ) (κ : ℝ) (hmono : Monotone σ) (hκ : 0 < κ)
    (hlip : ∀ x y : ℝ, |σ x - σ y| ≤ κ * |x - y|)
    (n : ℕ) (C : Circuit n) (f : (Fin n → Bool) → Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hC : ComputesSep σ C f δ) :
    ∃ ζ₀ ζ₁ : ℝ, δ / κ ≤ ζ₁ - ζ₀ ∧
      ∀ x : Fin n → Bool, (f x = true ↔ ζ₁ ≤ C.outPre σ x) ∧
        (f x = false ↔ C.outPre σ x ≤ ζ₀) := by
  obtain ⟨θ, -, hθ⟩ := hC
  have hdk : 0 ≤ δ / κ := div_nonneg hδ hκ.le
  have key : ∀ x x' : Fin n → Bool, f x = true → f x' = false →
      δ / κ < C.outPre σ x - C.outPre σ x' := by
    intro x x' hx hx'
    have h1 := (hθ x).2 hx
    have h2 := (hθ x').1 hx'
    rw [SigmoidWireAux.eval_eq] at h1 h2
    have hlt : C.outPre σ x' < C.outPre σ x := by
      by_contra hc
      have := hmono (not_lt.mp hc)
      linarith
    have h3 := hlip (C.outPre σ x) (C.outPre σ x')
    rw [abs_of_pos (sub_pos.mpr hlt)] at h3
    have h4 := le_abs_self (σ (C.outPre σ x) - σ (C.outPre σ x'))
    rw [div_lt_iff₀ hκ]
    linarith
  have hbool : ∀ x : Fin n → Bool, f x = true ∨ f x = false := fun x => by
    cases f x <;> simp
  by_cases hA : ∃ x, f x = true
  · obtain ⟨xa, hxa⟩ := hA
    obtain ⟨xm, hxm, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun x : Fin n → Bool => f x = true) (fun x => C.outPre σ x)
      ⟨xa, by simp [hxa]⟩
    have hxm' : f xm = true := (Finset.mem_filter.mp hxm).2
    have hmin' : ∀ x, f x = true → C.outPre σ xm ≤ C.outPre σ x := fun x hx =>
      hmin x (by simp [hx])
    by_cases hB : ∃ x, f x = false
    · obtain ⟨xb, hxb⟩ := hB
      obtain ⟨xM, hxM, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun x : Fin n → Bool => f x = false) (fun x => C.outPre σ x)
        ⟨xb, by simp [hxb]⟩
      have hxM' : f xM = false := (Finset.mem_filter.mp hxM).2
      have hmax' : ∀ x, f x = false → C.outPre σ x ≤ C.outPre σ xM := fun x hx =>
        hmax x (by simp [hx])
      have hk := key xm xM hxm' hxM'
      refine ⟨C.outPre σ xM, C.outPre σ xm, hk.le, fun x => ⟨⟨hmin' x, fun h => ?_⟩,
        ⟨hmax' x, fun h => ?_⟩⟩⟩
      · rcases hbool x with hx | hx
        · exact hx
        · have := hmax' x hx
          linarith
      · rcases hbool x with hx | hx
        · have := hmin' x hx
          linarith
        · exact hx
    · push Not at hB
      have hall : ∀ x, f x = true := fun x => by
        rcases hbool x with hx | hx
        · exact hx
        · exact absurd hx (hB x)
      refine ⟨C.outPre σ xm - δ / κ - 1, C.outPre σ xm, by linarith, fun x =>
        ⟨⟨fun _ => hmin' x (hall x), fun _ => hall x⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩
      · rw [hall x] at h
        exact absurd h (by simp)
      · have := hmin' x (hall x)
        linarith
  · push Not at hA
    have hall : ∀ x, f x = false := fun x => by
      rcases hbool x with hx | hx
      · exact absurd hx (hA x)
      · exact hx
    obtain ⟨xM, -, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin n → Bool)) (fun x => C.outPre σ x)
      ⟨fun _ => false, Finset.mem_univ _⟩
    refine ⟨C.outPre σ xM, C.outPre σ xM + δ / κ + 1, by linarith, fun x =>
      ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hmax x (Finset.mem_univ _), fun _ => hall x⟩⟩⟩
    · rw [hall x] at h
      exact absurd h (by simp)
    · have := hmax x (Finset.mem_univ _)
      linarith
