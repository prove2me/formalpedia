-- Prove2me | solution 1 for GongMSD.construction_4_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:48:06.980011+00:00
-- url     : https://prove2.me/submissions/c7bc43b5-bc6e-4876-8cf8-3aa46dd5b412

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace GongH9

lemma sum_pow_all {K : Type*} [Field K] [Fintype K] (i : ℕ) (hi : 0 < i) :
    ∑ x : K, x ^ i = if (Fintype.card K - 1) ∣ i then -1 else 0 := by
  classical
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have h1 : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simp only [φ, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩; exact u.ne_zero
    · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
  calc ∑ x : K, x ^ i = ∑ x ∈ Finset.univ \ {(0 : K)}, x ^ i := by
        rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ, Finset.sum_singleton,
          zero_pow hi.ne', add_zero]
    _ = ∑ x : Kˣ, (x ^ i : K) := by simp [φ, ← h1, Finset.univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units K i

lemma geo_fin (s : ℕ) : ∑ j : Fin s, 2 ^ (j : ℕ) + 1 = 2 ^ s := by
  induction s with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc, Fin.val_last]; omega

lemma digits_ones : ∀ (s : ℕ) (d : Fin s → ℕ), (∀ j, d j ≤ 2) →
    ∑ j : Fin s, d j * 2 ^ (j : ℕ) + 1 = 2 ^ s → ∀ j, d j = 1 := by
  intro s
  induction s with
  | zero => intro d _ _ j; exact j.elim0
  | succ n ih =>
    intro d hd h j
    rw [Fin.sum_univ_succ] at h
    have h2 : ∑ i : Fin n, d i.succ * 2 ^ ((i.succ : Fin (n+1)) : ℕ)
        = 2 * ∑ i : Fin n, d i.succ * 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      simp [pow_succ]; ring
    rw [h2] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have h0 := hd 0
    have hp : (2:ℕ) ^ (n+1) = 2 * 2 ^ n := by ring
    have hd0 : d 0 = 1 := by omega
    have := ih (fun i => d i.succ) (fun i => hd _) (by omega)
    refine Fin.cases hd0 (fun i => this i) j

lemma orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

lemma zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

lemma card_bin (s : ℕ) (hs : s ≠ 0) : Fintype.card (BinField s) = 2 ^ s := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 s hs

lemma exp_cases (s : ℕ) (hs : 1 ≤ s) (d : Fin s → ℕ) (hd : ∀ j, d j ≤ 2)
    (hdvd : (2 ^ s - 1) ∣ ∑ j : Fin s, d j * 2 ^ (j : ℕ)) :
    (∀ j, d j = 0) ∨ (∀ j, d j = 1) ∨ (∀ j, d j = 2) := by
  have hg := geo_fin s
  obtain ⟨c, hc⟩ := hdvd
  have hle : ∑ j : Fin s, d j * 2 ^ (j : ℕ) ≤ ∑ j : Fin s, 2 * 2 ^ (j : ℕ) :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hd j)
  rw [← Finset.mul_sum] at hle
  have hpos : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hM : ∑ j : Fin s, 2 ^ (j : ℕ) = 2 ^ s - 1 := by omega
  rw [hM, hc] at hle
  have hc2 : c ≤ 2 := by
    by_contra hcc
    have : (2 ^ s - 1) * 3 ≤ (2 ^ s - 1) * c := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases c
  · left
    intro j
    have := (Finset.sum_eq_zero_iff (s := Finset.univ) (f := fun j : Fin s => d j * 2 ^ (j : ℕ))).1
      (by simpa using hc) j (Finset.mem_univ _)
    simpa using this
  · right; left
    exact digits_ones s d hd (by omega)
  · right; right
    have hsum : ∑ j : Fin s, (2 - d j) * 2 ^ (j : ℕ) = 0 := by
      have : ∑ j : Fin s, (2 - d j) * 2 ^ (j : ℕ) + ∑ j : Fin s, d j * 2 ^ (j : ℕ)
          = 2 * ∑ j : Fin s, 2 ^ (j : ℕ) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have := hd j
        rw [← add_mul]; congr 1; omega
      omega
    intro j
    have := (Finset.sum_eq_zero_iff (s := Finset.univ)
      (f := fun j : Fin s => (2 - d j) * 2 ^ (j : ℕ))).1 hsum j (Finset.mem_univ _)
    have h3 : 2 - d j = 0 := by simpa using this
    have := hd j
    omega

/-- the affine power sum -/
lemma aff_sum (s : ℕ) (hs : 1 ≤ s) (d : Fin s → ℕ) (hd : ∀ j, d j ≤ 2) :
    ∑ x : BinField s, ∏ j : Fin s, (x ^ d j) ^ (2 ^ (j : ℕ)) =
      if (∀ j, d j = 1) ∨ (∀ j, d j = 2) then 1 else 0 := by
  have hcard := card_bin s (by omega)
  have hpos : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hrew : ∀ x : BinField s, ∏ j : Fin s, (x ^ d j) ^ (2 ^ (j : ℕ))
      = x ^ ∑ j : Fin s, d j * 2 ^ (j : ℕ) := by
    intro x; rw [← Finset.prod_pow_eq_pow_sum]; simp [pow_mul]
  simp only [hrew]
  have hneg : (-1 : BinField s) = 1 := by
    rw [neg_eq_iff_add_eq_zero]; exact CharTwo.add_self_eq_zero 1
  by_cases h0 : ∑ j : Fin s, d j * 2 ^ (j : ℕ) = 0
  · have hall : ∀ j, d j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff (s := Finset.univ)
        (f := fun j : Fin s => d j * 2 ^ (j : ℕ))).1 h0 j (Finset.mem_univ _)
      simpa using this
    have j0 : Fin s := ⟨0, by omega⟩
    rw [h0, if_neg]
    · simp only [pow_zero, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
      have : ((2 ^ s : ℕ) : BinField s) = 0 := by
        push_cast
        have h2 : (2 : BinField s) = 0 := by
          have := CharTwo.add_self_eq_zero (1 : BinField s); rw [← this]; norm_num
        rw [h2, zero_pow (by omega)]
      exact this
    · rintro (h | h)
      · have := h j0; rw [hall j0] at this; omega
      · have := h j0; rw [hall j0] at this; omega
  · rw [sum_pow_all _ (Nat.pos_of_ne_zero h0), hcard]
    by_cases hdv : (2 ^ s - 1) ∣ ∑ j : Fin s, d j * 2 ^ (j : ℕ)
    · rw [if_pos hdv, hneg]
      rcases exp_cases s hs d hd hdv with h | h | h
      · exfalso; apply h0; simp [h]
      · rw [if_pos (Or.inl h)]
      · rw [if_pos (Or.inr h)]
    · rw [if_neg hdv, if_neg]
      have hg := geo_fin s
      rintro (h | h)
      · apply hdv; simp only [h, one_mul]
        have : ∑ j : Fin s, 2 ^ (j : ℕ) = 2 ^ s - 1 := by omega
        rw [this]
      · apply hdv; simp only [h]
        rw [← Finset.mul_sum]
        have : ∑ j : Fin s, 2 ^ (j : ℕ) = 2 ^ s - 1 := by omega
        rw [this]; exact Dvd.intro_left 2 rfl

end GongH9

open GongH9

theorem solution (s : ℕ) (hs : 2 ≤ s) :
    IsXGenerator (mat413 (F := BinField s)) 2 ∧ TwistedSOrth s (mat413 (F := BinField s)) 2 ∧
      zDistance (mat413 (F := BinField s)) 2 = 2 := by
  have hcard := card_bin s (by omega)
  have h11 : (1 : BinField s) + 1 = 0 := CharTwo.add_self_eq_zero 1
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · -- linear independence
    have h4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    obtain ⟨t, ht0, ht1⟩ : ∃ t : BinField s, t ≠ 0 ∧ t ≠ 1 := by
      by_contra hcon
      push_neg at hcon
      have hsub : (Finset.univ : Finset (BinField s)) ⊆ {0, 1} := by
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · simp [hcon x hx]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at this
      have h2 : ({0, 1} : Finset (BinField s)).card ≤ 2 := Finset.card_le_two
      omega
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    have et := congrFun hg t
    simp [Fin.sum_univ_three, mat413] at e0 e1 et
    have hg2 : g 2 = 0 := e0
    rw [hg2] at e1 et
    simp at e1 et
    have hg1 : g 1 = - g 0 := by linear_combination e1
    rw [hg1] at et
    have : g 0 * (t * (t - 1)) = 0 := by linear_combination et
    have hg0 : g 0 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso
        rcases mul_eq_zero.1 h with h | h
        · exact ht0 h
        · exact ht1 (sub_eq_zero.1 h)
    intro i
    fin_cases i
    · exact hg0
    · simp [hg1, hg0]
    · exact hg2
  · -- twisted s-orthogonality
    intro a
    let d : Fin s → ℕ := fun j => ![2, 1, 0] (a j)
    have hd : ∀ j, d j ≤ 2 := by
      intro j; simp only [d]
      generalize a j = b; fin_cases b <;> simp
    have hG : ∀ (x : BinField s) (j : Fin s), mat413 (a j) x = x ^ d j := by
      intro x j; simp only [d]
      generalize a j = b; fin_cases b <;> simp [mat413]
    simp only [hG]
    rw [aff_sum s (by omega) d hd]
    have j0 : Fin s := ⟨0, by omega⟩
    have hd1 : ∀ j, d j = 1 ↔ a j = 1 := by
      intro j; simp only [d]
      generalize a j = b; fin_cases b <;> simp
    have hd2 : ∀ j, d j = 2 ↔ a j = 0 := by
      intro j; simp only [d]
      generalize a j = b; fin_cases b <;> simp
    simp only [hd1, hd2]
    by_cases hc : (∀ j, a j = 1) ∨ (∀ j, a j = 0)
    · rw [if_pos hc, if_pos]
      rcases hc with h | h
      · exact ⟨fun j j' => by rw [h j, h j'], fun j => by rw [h j]; simp⟩
      · exact ⟨fun j j' => by rw [h j, h j'], fun j => by rw [h j]; simp⟩
    · rw [if_neg hc, if_neg]
      rintro ⟨hall, hlt⟩
      apply hc
      have := hlt j0
      have hj0 : a j0 = 0 ∨ a j0 = 1 := by
        generalize a j0 = b at this; fin_cases b <;> simp at this ⊢
      rcases hj0 with h | h
      · right; intro j; rw [hall j j0, h]
      · left; intro j; rw [hall j j0, h]
  · -- Z distance
    unfold zDistance
    have hstab : ∀ v : BinField s → BinField s,
        IsOrthTo v (stabSpace (mat413 (F := BinField s)) 2) ↔ ∑ x, v x = 0 := by
      intro v
      unfold stabSpace
      rw [orth_span]
      constructor
      · intro h
        have := h (mat413 2) ⟨2, by simp, rfl⟩
        simpa [mat413, dotProduct] using this
      · rintro h _ ⟨a, ha, rfl⟩
        fin_cases a
        · simp at ha
        · simp at ha
        · simpa [mat413, dotProduct] using h
    apply zdist_eq _ _ 2
    · intro v h1 h2
      rw [hstab] at h1
      by_contra hlt
      apply h2
      have hv : v = 0 := by
        by_contra hv
        obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
          by_contra hh; push_neg at hh; exact hv (funext hh)
        have hothers : ∀ y, y ≠ x → v y = 0 := by
          intro y hy
          by_contra hvy
          apply hlt
          unfold hammingNorm
          have : 1 < (Finset.univ.filter fun i => v i ≠ 0).card := by
            rw [Finset.one_lt_card]
            exact ⟨y, by simp [hvy], x, by simp [hx], hy⟩
          exact this
        rw [Finset.sum_eq_single x (fun y _ hy => hothers y hy) (by simp)] at h1
        exact hx h1
      rw [hv]
      intro w _; simp
    · -- witness
      show IsOrthTo (Pi.single 0 1 + Pi.single 1 1 : BinField s → BinField s) _
      rw [hstab]
      have : ∑ x : BinField s, (Pi.single 0 1 + Pi.single 1 1 : BinField s → BinField s) x
          = 1 + 1 := by
        simp [Finset.sum_add_distrib]
      rw [this, h11]
    · intro h
      have := h (mat413 1) (Submodule.subset_span ⟨1, rfl⟩)
      simp [mat413, add_dotProduct] at this
    · unfold hammingNorm
      have hsub : (Finset.univ.filter fun i =>
          (Pi.single 0 1 + Pi.single 1 1 : BinField s → BinField s) i ≠ 0) ⊆ {0, 1} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hcon
        push_neg at hcon
        apply hx
        simp [Pi.single_apply, hcon.1, hcon.2]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
