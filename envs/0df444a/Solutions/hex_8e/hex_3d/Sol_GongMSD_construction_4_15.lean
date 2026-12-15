-- Prove2me | solution 1 for GongMSD.construction_4_15
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:53:02.030235+00:00
-- url     : https://prove2.me/submissions/5946b0b0-ac90-459e-b28e-da6d7399260f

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
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega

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

theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat415 ω) 1 ∧ ThreeOrth (mat415 ω) 1 ∧ zDistance (mat415 ω) 1 = 2 ∧
      ImplementsUpToClifford 8
        (tExponent (fun i : Fin 12 => if i.val % 3 = 2 then -1 else 1)
          ![![0,0,0, 1,0,1, 0,1,1, 1,1,0], ![0,0,0, 0,1,1, 1,1,0, 1,0,1],
            ![1,0,1, 1,0,1, 1,0,1, 1,0,1], ![0,1,1, 0,1,1, 0,1,1, 0,1,1]])
        (fun z => 2 * liftBit 8 (z 0) * liftBit 8 (z 1)) := by
  have h11 : (1 : BinField 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have h2 : (2 : BinField 2) = 0 := by rw [← h11]; norm_num
  have h3 : ω ^ 3 = 1 := by linear_combination (ω + 1) * hω + ω * h2
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    simp [Fin.sum_univ_two, mat415] at e0 e1
    rw [e0] at e1
    simp at e1
    intro i
    fin_cases i
    · exact e1
    · exact e0
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [mat415, Fin.sum_univ_four]
    · linear_combination (ω ^ 3 + 2) * h3 + h2
    · linear_combination (ω ^ 2 - ω + 1) * hω + (ω ^ 2 - ω + 1) * (ω + 1) * h2
    · linear_combination (ω ^ 2 - ω + 1) * hω + (ω ^ 2 - ω + 1) * (ω + 1) * h2
    · linear_combination hω + (ω + 1) * h2
    · linear_combination (ω ^ 2 - ω + 1) * hω + (ω ^ 2 - ω + 1) * (ω + 1) * h2
    · linear_combination hω + (ω + 1) * h2
    · linear_combination hω + (ω + 1) * h2
    · linear_combination 2 * h2
  · unfold zDistance
    have hstab : ∀ v : Fin 4 → BinField 2,
        IsOrthTo v (stabSpace (mat415 ω) 1) ↔ ∑ x, v x = 0 := by
      intro v
      unfold stabSpace
      rw [orth_span]
      constructor
      · intro h
        have := h (mat415 ω 1) ⟨1, by simp, rfl⟩
        simpa [mat415, dotProduct, Fin.sum_univ_four] using this
      · rintro h _ ⟨a, ha, rfl⟩
        fin_cases a
        · simp at ha
        · simpa [mat415, dotProduct, Fin.sum_univ_four] using h
    apply zdist_eq _ _ 2
    · intro v h1 h2'
      rw [hstab] at h1
      by_contra hlt
      apply h2'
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
    · show IsOrthTo (![1, 1, 0, 0] : Fin 4 → BinField 2) _
      rw [hstab]
      simp [Fin.sum_univ_four, h11]
    · intro h
      have := h (mat415 ω 0) (Submodule.subset_span ⟨0, rfl⟩)
      simp [mat415, dotProduct, Fin.sum_univ_four] at this
    · unfold hammingNorm
      have hsub : (Finset.univ.filter fun i => (![1, 1, 0, 0] : Fin 4 → BinField 2) i ≠ 0)
          ⊆ {0, 1} := by
        intro x hx
        fin_cases x <;> simp at hx ⊢
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · refine ⟨0, ![1, 1, 0, 0], fun j l => if j = 0 ∧ l = 1 then 1 else 0, ?_⟩
    have key : ∀ z0 z1 z2 z3 : ZMod 2,
        tExponent (fun i : Fin 12 => if i.val % 3 = 2 then -1 else 1)
          ![![0,0,0, 1,0,1, 0,1,1, 1,1,0], ![0,0,0, 0,1,1, 1,1,0, 1,0,1],
            ![1,0,1, 1,0,1, 1,0,1, 1,0,1], ![0,1,1, 0,1,1, 0,1,1, 0,1,1]] ![z0, z1, z2, z3]
          - 2 * liftBit 8 (z0) * liftBit 8 (z1) =
        0 + ((8 / 4 : ℕ) : ZMod 8) * ∑ j, (![1, 1, 0, 0] : Fin 4 → ZMod 8) j * liftBit 8 (![z0, z1, z2, z3] j) +
          ((8 / 2 : ℕ) : ZMod 8) * ∑ j : Fin 4, ∑ l : Fin 4, (if j = 0 ∧ l = 1 then (1 : ZMod 8) else 0) *
            liftBit 8 (![z0, z1, z2, z3] j) * liftBit 8 (![z0, z1, z2, z3] l) := by
      unfold tExponent liftBit
      decide
    intro w
    have hw : w = ![w 0, w 1, w 2, w 3] := by
      funext i; fin_cases i <;> rfl
    have := key (w 0) (w 1) (w 2) (w 3)
    rw [← hw] at this
    exact this
