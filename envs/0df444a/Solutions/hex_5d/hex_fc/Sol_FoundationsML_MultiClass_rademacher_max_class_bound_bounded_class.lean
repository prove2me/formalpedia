-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_max_class_bound_bounded_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:50.172626+00:00
-- url     : https://prove2.me/submissions/92c87397-5811-42b9-922a-b7e9ccace7b5

import Mathlib
import Theorems.hex_5c.hex_20.Thm_FoundationsML_MultiClass_rademacher_max_class_bound

open Finset

theorem solution {n : ℕ} (l : ℕ) (V : Set (Fin n → ℝ)) (hV : Bornology.IsBounded V) (hne : V.Nonempty) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        max (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)) 0) ≤
      (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ v : V, max (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i) 0)) ∧
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        |∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)|) ≤
      2 * (l + 1) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ v : V, |∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i|)) := by
  classical
  have : Nonempty V := hne.to_subtype
  obtain ⟨R, hR⟩ := hV.exists_norm_le
  have hcoord : ∀ v ∈ V, ∀ i, |v i| ≤ R := fun v hv i =>
    ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i).trans (hR v hv)
  have hsgn : ∀ (s : Fin n → Bool) i (x : ℝ), |(if s i then (1 : ℝ) else -1) * x| = |x| := by
    intro s i x; split_ifs <;> simp
  -- generic bound for |∑ ε_i x_i| when |x_i| ≤ R
  have hsum : ∀ (s : Fin n → Bool) (x : Fin n → ℝ), (∀ i, |x i| ≤ R) →
      |∑ i, (if s i then 1 else -1) * x i| ≤ ∑ _i : Fin n, R := fun s x hx =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rw [hsgn]; exact hx i)
  have hmaxc : ∀ (c : Fin (l + 1) → V) i, |univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)| ≤ R := by
    intro c i
    obtain ⟨r, -, hr⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (l + 1))) (fun r => (c r : Fin n → ℝ) i)
    rw [hr]; exact hcoord _ (c r).2 i
  -- the two families of functionals, parametrized by f ∈ {pos, abs}
  have main : ∀ (f : ℝ → ℝ) (K : ℝ), (∀ x, |f x| ≤ |x| + 0) → Continuous f →
      (∀ {κ : Type} [Fintype κ] [Nonempty κ] (H : κ → Fin n → ℝ),
        (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c : Fin (l + 1) → κ =>
          f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => H (c r) i))) ≤
        K * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
          univ.sup' univ_nonempty (fun a => f (∑ i, (if s i then 1 else -1) * H a i)))) → 0 ≤ K →
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) ≤
      K * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ v : V, f (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i))) := by
    intro f K hf _ hfin hK
    have hbA : ∀ s : Fin n → Bool, BddAbove (Set.range fun c : Fin (l + 1) → V =>
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) := by
      intro s; refine ⟨∑ _i : Fin n, R, ?_⟩; rintro _ ⟨c, rfl⟩
      refine (le_abs_self _).trans ((hf _).trans ?_); rw [add_zero]
      exact hsum s _ (hmaxc c)
    have hbB : ∀ s : Fin n → Bool, BddAbove (Set.range fun v : V => f (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i)) := by
      intro s; refine ⟨∑ _i : Fin n, R, ?_⟩; rintro _ ⟨v, rfl⟩
      refine (le_abs_self _).trans ((hf _).trans ?_); rw [add_zero]
      exact hsum s _ (hcoord _ v.2)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hex : ∀ s : Fin n → Bool, ∃ c : Fin (l + 1) → V, (⨆ c : Fin (l + 1) → V,
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) - δ <
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i)) :=
      fun s => exists_lt_of_lt_ciSup (by linarith)
    choose cs hcs using hex
    let F : Finset (Fin n → ℝ) := (univ : Finset ((Fin n → Bool) × Fin (l + 1))).image
      fun p => (cs p.1 p.2 : Fin n → ℝ)
    have hFV : ∀ x ∈ F, x ∈ V := by
      intro x hx; simp only [F, mem_image, mem_univ, true_and] at hx
      obtain ⟨p, rfl⟩ := hx; exact (cs p.1 p.2).2
    have hmem : ∀ s r, (cs s r : Fin n → ℝ) ∈ F := fun s r => mem_image_of_mem _ (mem_univ (s, r))
    have : Nonempty F := ⟨⟨_, hmem (fun _ => true) 0⟩⟩
    have h1 := hfin (κ := F) (fun a => (a : Fin n → ℝ))
    have hL : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, ((⨆ c : Fin (l + 1) → V,
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) - δ) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun c : Fin (l + 1) → F =>
          f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => ((c r : F) : Fin n → ℝ) i))) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (hcs s).le.trans ?_) (by positivity)
      exact le_sup' (fun c : Fin (l + 1) → F =>
          f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => ((c r : F) : Fin n → ℝ) i)))
        (mem_univ fun r => ⟨_, hmem s r⟩)
    have hR2 : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
          univ.sup' univ_nonempty (fun a : F => f (∑ i, (if s i then 1 else -1) * (a : Fin n → ℝ) i)) ≤
        (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
          (⨆ v : V, f (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => sup'_le _ _ fun a _ => ?_) (by positivity)
      exact le_ciSup (f := fun v : V => f (∑ i, (if s i then 1 else -1) * (v : Fin n → ℝ) i)) (hbB s)
        ⟨a.1, hFV a.1 a.2⟩
    have hsplit : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, ((⨆ c : Fin (l + 1) → V,
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) - δ) =
        (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ c : Fin (l + 1) → V,
        f (∑ i, (if s i then 1 else -1) * univ.sup' univ_nonempty (fun r => (c r : Fin n → ℝ) i))) - δ := by
      rw [sum_sub_distrib, mul_sub]; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
    have := hL.trans (h1.trans (mul_le_mul_of_nonneg_left hR2 hK))
    rw [hsplit] at this; linarith
  refine ⟨?_, ?_⟩
  · have hmx : ∀ {α : Type} (t : Finset α) (ht : t.Nonempty) (g : α → ℝ),
        max (t.sup' ht g) 0 = t.sup' ht (fun x => max (g x) 0) := fun t ht g =>
      apply_sup'_eq_sup'_comp ht (fun x : ℝ => max x 0) (fun x y => sup_sup_distrib_right x y 0)
    refine main (fun x => max x 0) (l + 1) (fun x => ?_) (by fun_prop) (fun H => ?_) (by positivity)
    · rw [add_zero]; rcases le_total x 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
    · have h := (FoundationsML.MultiClass.rademacher_max_class_bound l H).1
      simp only [hmx] at h; exact h
  · exact main (fun x => |x|) (2 * (l + 1)) (fun x => by simp) (by fun_prop)
      (fun H => (FoundationsML.MultiClass.rademacher_max_class_bound l H).2) (by positivity)
