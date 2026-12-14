-- Prove2me | solution 1 for BartlettNN.Margin.Minf_squash_le_Minf_quantized
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:00.091343+00:00
-- url     : https://prove2.me/submissions/8783162a-b284-44e1-8a17-4739af01df31

import Mathlib
import Definitions.hex_ac.hex_c8.Def_BartlettNN_Margin_Classification
import Definitions.hex_ea.hex_77.Def_BartlettNN_Margin_FatShattering
import Definitions.hex_b0.hex_38.Def_BartlettNN_Margin_Squash
import Definitions.hex_8e.hex_7b.Def_BartlettNN_Margin_Covering

open BartlettNN.Margin

private lemma quantize_gap {a u v : ℝ} (ha : 0 < a) (h : 4 * a ≤ u - v) :
    4 * a ≤ quantize a u - quantize a v := by
  have hs : (v - a / 2) / a + 4 ≤ (u - a / 2) / a := by
    field_simp
    linarith
  have hc := Int.ceil_mono hs
  rw [Int.ceil_add_ofNat] at hc
  have hr : (⌈(v - a / 2) / a⌉ : ℝ) + 4 ≤ (⌈(u - a / 2) / a⌉ : ℝ) := by
    exact_mod_cast hc
  unfold quantize
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) ha.le

private lemma quantized_separation {X : Type*} {n : ℕ} (x : Fin n → X)
    {f g : X → ℝ} {γ : ℝ} (hγ : 0 < γ) (h : γ / 2 ≤ dInf x f g) :
    γ / 2 ≤ dInf x (quantize (γ / 8) ∘ f) (quantize (γ / 8) ∘ g) := by
  unfold dInf at h ⊢
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    rw [Real.iSup_of_isEmpty] at h
    linarith
  | inr hn =>
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |f (x i) - g (x i)|)
    rw [← hi] at h
    refine le_ciSup_of_le (Set.finite_range _).bddAbove i ?_
    have ha : 0 < γ / 8 := by positivity
    have he : γ / 2 = 4 * (γ / 8) := by ring
    simp only [Function.comp_apply, he, abs_eq_max_neg, neg_sub, le_max_iff] at h ⊢
    exact h.imp (quantize_gap ha) (quantize_gap ha)

theorem solution {X : Type*} (H : Set (X → ℝ)) (γ : ℝ) (hγ : 0 < γ)
    (m : ℕ) :
    Minf (squashClass γ H) (γ / 2) (2 * m)
      ≤ Minf ((fun f => quantize (γ / 8) ∘ f) '' squashClass γ H) (γ / 2) (2 * m) := by
  classical
  let q : (X → ℝ) → X → ℝ := fun f => quantize (γ / 8) ∘ f
  unfold Minf
  refine iSup_mono fun x => iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
  have keep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → γ / 2 ≤ dInf x (q f) (q g) :=
    fun f hf g hg hfg => quantized_separation x hγ (hsep f hf g hg hfg)
  have hinj : Set.InjOn q (S : Set (X → ℝ)) := by
    intro f hf g hg heq
    by_contra hne
    have h := keep f hf g hg hne
    rw [heq] at h
    simp only [dInf, sub_self, abs_zero, Real.iSup_const_zero] at h
    linarith
  refine le_iSup_of_le (S.image q) ?_
  have hsub : (S.image q : Set (X → ℝ)) ⊆ q '' squashClass γ H := by
    rw [Finset.coe_image]
    exact Set.image_mono hS
  refine le_iSup_of_le hsub ?_
  have hsep' : ∀ u ∈ S.image q, ∀ v ∈ S.image q, u ≠ v → γ / 2 ≤ dInf x u v := by
    intro u hu v hv huv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    exact keep f hf g hg (fun heq => huv (congrArg q heq))
  refine le_iSup_of_le hsep' ?_
  rw [Finset.card_image_iff.mpr hinj]
