-- Prove2me | solution 1 for SteinerNav.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:30:36.236598+00:00
-- url     : https://prove2.me/submissions/c899c206-e253-4258-a35c-f850fec0e0e6

import Definitions.hex_a4.hex_b6.Def_SteinerNav_IsSteinerNavigable
import Theorems.hex_0f.hex_c7.Thm_SteinerNav_Supplement_lemma_5_8

open SteinerNav SteinerNav.Supplement MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace SteinerNav.TheoremFourReduction

-- Lemma 5.6: a covering endpoint determines a single cap, even at a Steiner point.
private theorem covered_in_cap {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    {s t v : Pt d} (hs : ‖s‖ = γ / 2) (ht : ‖t‖ = 1)
    (hcov : Covers (1 + γ) s v t) :
    v ≠ 0 ∧ Real.sqrt γ / 2 < ⟪t, ‖v‖⁻¹ • v⟫ := by
  let ρ := (1 + γ / 2) / (1 + γ)
  let a := Real.sqrt γ / 2
  have hα : 0 < 1 + γ := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := (div_lt_iff₀ hα).2 (by linarith)
  have hdist : dist v t < ρ := by
    have hst : dist s t ≤ 1 + γ / 2 := by
      have H := dist_triangle s 0 t
      rw [dist_zero_right, dist_zero_left, hs, ht] at H
      linarith
    exact (show dist v t < dist s t / (1 + γ) from hcov).trans_le
      (div_le_div_of_nonneg_right hst hα.le)
  have hv : v ≠ 0 := by
    intro heq
    rw [heq, dist_zero_left, ht] at hdist
    linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hρgap : γ / 4 ≤ 1 - ρ := by
    dsimp [ρ]
    rw [one_sub_div hα.ne', le_div_iff₀ hα]
    nlinarith [mul_le_mul_of_nonneg_left hγ₁ hγ.le]
  have hrhosq : ρ ^ 2 ≤ ρ := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hρ₁.le hρ
  have ha_sq : a ^ 2 = γ / 4 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt hγ.le]
    ring
  have hdistsq := pow_lt_pow_left₀ hdist dist_nonneg (by decide : 2 ≠ 0)
  rw [dist_eq_norm_sub, norm_sub_sq_real, ht, real_inner_comm t v] at hdistsq
  refine ⟨hv, ?_⟩
  change a < ⟪t, ‖v‖⁻¹ • v⟫
  rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hvpos]
  nlinarith [sq_nonneg (‖v‖ - a)]

/-- Count a finite family by summing the size bound over its fibers. -/
private theorem card_le_mul_of_fibers {A B : Type*} [DecidableEq B]
    (X : Finset A) (Y : Finset B) (f : A → B) (K : ℕ) (hf : ∀ a ∈ X, f a ∈ Y)
    (hK : ∀ b ∈ Y, (X.filter fun a => f a = b).card ≤ K) : X.card ≤ Y.card * K := by
  calc
    X.card = ∑ b ∈ Y, (X.filter fun a => f a = b).card :=
      Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ Y, K := Finset.sum_le_sum hK
    _ = _ := by simp

private theorem edge_count {d m : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (ω : TwoShellSpace m d) (ht : ∀ i, ‖ω.1 i‖ = 1) (hs : ∀ i, ‖ω.2 i‖ = 1)
    (hinj : Function.Injective ω.2) (K : ℕ)
    (hcap : ∀ w : Pt d, ‖w‖ = 1 →
      (Finset.univ.filter fun i : Fin m => Real.sqrt γ / 2 < ⟪ω.1 i, w⟫).card ≤ K)
    (R : Finset (Pt d)) (E : Finset (Pt d × Pt d))
    (hG : IsSteinerNavigable (1 + γ) (twoShell γ ω) R E) :
    m ^ 2 ≤ E.card * K := by
  classical
  let S := twoShellSources γ ω
  have hS_card : S.card = m := by
    unfold S twoShellSources
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j heq
      apply hinj
      exact smul_right_injective (Pt d) (by positivity : γ / 2 ≠ 0) heq
  have hS_norm (s : Pt d) (hs_mem : s ∈ S) : ‖s‖ = γ / 2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs_mem
    simp [norm_smul, hs i, abs_of_nonneg hγ.le]
  let outgoing (s : Pt d) := E.filter fun e => e.1 = s
  have hsource_count (s : Pt d) (hs_mem : s ∈ S) : m ≤ (outgoing s).card * K := by
    have hstart : s ∈ twoShell γ ω ∪ R :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hs_mem)
    have hchoice (i : Fin m) : ∃ v, (s, v) ∈ E ∧ Covers (1 + γ) s v (ω.1 i) := by
      have hm : ω.1 i ∈ twoShell γ ω := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hne : ω.1 i ≠ s := by
        intro heq
        have H := ht i
        rw [heq, hS_norm s hs_mem] at H
        linarith
      exact hG.2.2 s hstart (ω.1 i) hm hne
    choose v hv hcov using hchoice
    have hf (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) :
        (s, v i) ∈ outgoing s := Finset.mem_filter.mpr ⟨hv i, rfl⟩
    have hK (e : Pt d × Pt d) (_ : e ∈ outgoing s) :
        (Finset.univ.filter fun i : Fin m => (s, v i) = e).card ≤ K := by
      by_cases he0 : e.2 = 0
      · have hempty : (Finset.univ.filter fun i : Fin m => (s, v i) = e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          have hv_eq := congrArg Prod.snd (Finset.mem_filter.mp hi).2
          exact (covered_in_cap hγ hγ₁ (hS_norm s hs_mem) (ht i) (hcov i)).1
            (hv_eq.trans he0)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · let w := ‖e.2‖⁻¹ • e.2
        have hw : ‖w‖ = 1 := by
          simp [w, norm_smul, norm_ne_zero_iff.mpr he0]
        apply le_trans (Finset.card_le_card ?_) (hcap w hw)
        intro i hi
        have hv_eq : v i = e.2 := congrArg Prod.snd (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [w, hv_eq] using
          (covered_in_cap hγ hγ₁ (hS_norm s hs_mem) (ht i) (hcov i)).2
    simpa only [Finset.card_univ, Fintype.card_fin] using
      card_le_mul_of_fibers Finset.univ (outgoing s) (fun i => (s, v i)) K hf hK
  let counted := E.filter fun e => e.1 ∈ S
  have hsum : counted.card = ∑ s ∈ S, (outgoing s).card := by
    have hmem (e : Pt d × Pt d) (he : e ∈ counted) : e.1 ∈ S := (Finset.mem_filter.mp he).2
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    apply Finset.sum_congr rfl
    intro s hs_mem
    congr 1
    ext e
    simp only [counted, outgoing, Finset.mem_filter]
    constructor
    · rintro ⟨⟨he, _⟩, hes⟩
      exact ⟨he, hes⟩
    · rintro ⟨he, rfl⟩
      exact ⟨⟨he, hs_mem⟩, rfl⟩
  calc
    m ^ 2 = ∑ _s ∈ S, m := by simp [hS_card, pow_two]
    _ ≤ ∑ s ∈ S, (outgoing s).card * K := Finset.sum_le_sum hsource_count
    _ = counted.card * K := by rw [← Finset.sum_mul, hsum]
    _ ≤ E.card * K := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))

end SteinerNav.TheoremFourReduction

open SteinerNav.TheoremFourReduction

theorem solution (d n : ℕ) (hn : 4 ≤ n) (hev : Even n) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hd : 128 * Real.log n ≤ ((d : ℝ) - 1) * (α - 1)) :
    ∃ G : Set (TwoShellSpace (n / 2) d), MeasurableSet G ∧
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ twoShellLaw (n / 2) d G ∧
      ∀ ω ∈ G, ∀ (R : Finset (Pt d)) (E : Finset (Pt d × Pt d)),
        IsSteinerNavigable α (twoShell (α - 1) ω) R E →
          (n : ℝ) ^ 2 * (α - 1) / (4096 * Real.log (2 / (α - 1))) ≤ (E.card : ℝ) := by
  let γ := α - 1
  have hγ : 0 < γ := sub_pos.mpr hα1
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; linarith
  obtain ⟨G, hGm, hGlaw, hGood⟩ := lemma_5_8 d n hn γ hγ hγ₁ hd
  refine ⟨G, hGm, hGlaw, ?_⟩
  intro ω hω R E hG
  obtain ⟨ht, hs, hinj, hcap⟩ := hGood ω hω
  let A := 512 / γ * Real.log (2 / γ)
  let K : ℕ := ⌈A⌉₊
  have hα : 1 + γ = α := by dsimp [γ]; ring
  have hcount := edge_count hγ hγ₁ ω ht hs hinj K hcap R E (hα ▸ hG)
  have hcountR : ((n / 2 : ℕ) : ℝ) ^ 2 ≤ (E.card : ℝ) * (K : ℝ) := by exact_mod_cast hcount
  have hratio : 2 ≤ 2 / γ := (le_div_iff₀ hγ).2 (by linarith)
  have hlog : (1 / 2 : ℝ) ≤ Real.log (2 / γ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hratio)
  have hlog_pos : 0 < Real.log (2 / γ) := by linarith
  have hA : 1 ≤ A := by
    have h512 : 512 ≤ 512 / γ := (le_div_iff₀ hγ).2 (by linarith)
    have H := mul_le_mul h512 hlog (by norm_num) (by positivity : 0 ≤ 512 / γ)
    dsimp [A]
    linarith
  have hK : (K : ℝ) ≤ 2 * A := by
    have H : (K : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hev
    exact_mod_cast (show n = 2 * (n / 2) by omega)
  have hbound := hcountR.trans (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg E.card))
  change (n : ℝ) ^ 2 * γ / (4096 * Real.log (2 / γ)) ≤ (E.card : ℝ)
  apply (div_le_iff₀ (by positivity : 0 < 4096 * Real.log (2 / γ))).2
  have hscaled := mul_le_mul_of_nonneg_right hbound hγ.le
  have hcancel : 2 * A * γ = 1024 * Real.log (2 / γ) := by
    dsimp [A]
    field_simp
    ring
  rw [mul_assoc (E.card : ℝ), hcancel] at hscaled
  rw [hn2]
  nlinarith
