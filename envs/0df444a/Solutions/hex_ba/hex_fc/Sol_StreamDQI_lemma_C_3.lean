-- Prove2me | solution 1 for StreamDQI.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:07:02.624679+00:00
-- url     : https://prove2.me/submissions/e1b3e830-ba68-401e-acd8-a7421a054d63

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open StreamDQI

namespace LC3

variable {R : ℕ}

lemma mem_lambdaSet {w : ℕ} {v : Fin (R - 1) → ℕ} : v ∈ lambdaSet R w ↔ tailWeight v ≤ w := by
  unfold lambdaSet
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h j
  have h1 : ((j : ℕ) + 1) * v j ≤ tailWeight v := by
    unfold tailWeight
    exact Finset.single_le_sum (f := fun j : Fin (R - 1) => ((j : ℕ) + 1) * v j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : v j ≤ ((j : ℕ) + 1) * v j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Vectors of weight exactly `s`. -/
def Ex (R s : ℕ) : Finset (Fin (R - 1) → ℕ) := (lambdaSet R s).filter fun v => tailWeight v = s

lemma card_succ (s : ℕ) :
    (lambdaSet R (s + 1)).card = (lambdaSet R s).card + (Ex R (s + 1)).card := by
  have h1 : lambdaSet R s = (lambdaSet R (s + 1)).filter fun v => tailWeight v ≤ s := by
    ext v
    simp only [Finset.mem_filter, mem_lambdaSet]
    omega
  have h2 : Ex R (s + 1) = (lambdaSet R (s + 1)).filter fun v => ¬ tailWeight v ≤ s := by
    ext v
    simp only [Ex, Finset.mem_filter, mem_lambdaSet]
    omega
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

/-- The shifted vector `v - k e_j + i e_0`. -/
def shiftV (hR : 2 ≤ R) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (k i : ℕ) : Fin (R - 1) → ℕ :=
  fun l => v l - (if l = j then k else 0) + (if (l : ℕ) = 0 then i else 0)

lemma wt_shiftV (hR : 2 ≤ R) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (k i : ℕ) (hk : k ≤ v j) :
    (tailWeight (shiftV hR j v k i) : ℤ) = tailWeight v - ((j : ℕ) + 1) * k + i := by
  unfold tailWeight shiftV
  push_cast
  have e : ∀ l : Fin (R - 1), (((l : ℕ) + 1 : ℕ) : ℤ) * ((v l - (if l = j then k else 0) +
      (if (l : ℕ) = 0 then i else 0) : ℕ) : ℤ) =
      ((l : ℕ) + 1 : ℤ) * (v l : ℤ) - (if l = j then ((j : ℕ) + 1 : ℤ) * k else 0) +
        (if (l : ℕ) = 0 then (i : ℤ) else 0) := by
    intro l
    by_cases h1 : l = j
    · subst h1
      by_cases h2 : (l : ℕ) = 0
      · rw [if_pos rfl, if_pos h2, if_pos rfl, if_pos h2]
        push_cast [Nat.cast_sub hk]
        rw [h2]
        ring
      · rw [if_pos rfl, if_neg h2, if_pos rfl, if_neg h2]
        push_cast [Nat.cast_sub hk]
        ring
    · by_cases h2 : (l : ℕ) = 0
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Nat.sub_zero]
        push_cast
        rw [h2]
        ring
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, Nat.sub_zero]
        push_cast
        ring
  have e' := Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => e l)
  push_cast at e'
  rw [e', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j,
    if_pos (Finset.mem_univ _)]
  have h0 : ∑ l : Fin (R - 1), (if (l : ℕ) = 0 then (i : ℤ) else 0) = i := by
    rw [Finset.sum_eq_single_of_mem (⟨0, by omega⟩ : Fin (R - 1)) (Finset.mem_univ _)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      exact Fin.ext h
  rw [h0]

/-- Key counting inequality: `(j+1) Σ_{wt v = s+1} v_j ≤ Λ(s)`. -/
lemma key_j (hR : 2 ≤ R) (s : ℕ) (j : Fin (R - 1)) :
    ((j : ℕ) + 1) * ∑ v ∈ Ex R (s + 1), v j ≤ (lambdaSet R s).card := by
  classical
  set T := ((Ex R (s + 1)).sigma fun v => Finset.Icc 1 (v j)) ×ˢ Finset.range ((j : ℕ) + 1) with hT
  have hcard : T.card = ((j : ℕ) + 1) * ∑ v ∈ Ex R (s + 1), v j := by
    rw [hT, Finset.card_product, Finset.card_sigma, Finset.card_range, mul_comm]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun x => shiftV hR j x.1.1 x.1.2 x.2)
  · intro x hx
    simp only [hT, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_Icc, Finset.mem_range] at hx
    obtain ⟨⟨hv, hk1, hk2⟩, hi⟩ := hx
    simp only [Ex, Finset.mem_filter] at hv
    simp only [Finset.mem_coe, mem_lambdaSet]
    have hw := wt_shiftV hR j x.1.1 x.1.2 x.2 hk2
    rw [hv.2] at hw
    have : ((j : ℕ) + 1 : ℤ) * (x.1.2 : ℤ) ≥ (j : ℕ) + 1 := by
      have : (1 : ℤ) ≤ x.1.2 := by exact_mod_cast hk1
      nlinarith
    have : (x.2 : ℤ) ≤ j := by exact_mod_cast (Nat.lt_succ_iff.mp hi)
    omega
  · intro x hx y hy hxy
    simp only [hT, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_Icc, Finset.mem_range] at hx hy
    obtain ⟨⟨hv1, hk11, hk12⟩, hi1⟩ := hx
    obtain ⟨⟨hv2, hk21, hk22⟩, hi2⟩ := hy
    simp only [Ex, Finset.mem_filter] at hv1 hv2
    have hw1 := wt_shiftV hR j x.1.1 x.1.2 x.2 hk12
    have hw2 := wt_shiftV hR j y.1.1 y.1.2 y.2 hk22
    simp only at hxy
    rw [hxy, hv1.2] at hw1
    rw [hv2.2] at hw2
    have hk : x.1.2 = y.1.2 := by
      have e1 : ((j : ℕ) + 1 : ℤ) * x.1.2 - x.2 = ((j : ℕ) + 1 : ℤ) * y.1.2 - y.2 := by linarith
      have b1 : (x.2 : ℤ) ≤ j := by exact_mod_cast (Nat.lt_succ_iff.mp hi1)
      have b2 : (y.2 : ℤ) ≤ j := by exact_mod_cast (Nat.lt_succ_iff.mp hi2)
      have b3 : (0 : ℤ) ≤ x.2 := by positivity
      have b4 : (0 : ℤ) ≤ y.2 := by positivity
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (x.1.2 : ℤ) + 1 ≤ y.1.2 := by exact_mod_cast h
        nlinarith
      · have : (y.1.2 : ℤ) + 1 ≤ x.1.2 := by exact_mod_cast h
        nlinarith
    have hi : x.2 = y.2 := by
      have e1 : ((j : ℕ) + 1 : ℤ) * x.1.2 - x.2 = ((j : ℕ) + 1 : ℤ) * y.1.2 - y.2 := by linarith
      rw [hk] at e1
      omega
    have hv : x.1.1 = y.1.1 := by
      funext l
      have := congrFun hxy l
      simp only [shiftV, hk, hi] at this
      by_cases h1 : l = j
      · subst h1
        rw [hk] at hk12
        split_ifs at this <;> omega
      · split_ifs at this <;> omega
    obtain ⟨⟨v1, k1⟩, i1⟩ := x
    obtain ⟨⟨v2, k2⟩, i2⟩ := y
    simp only at hv hk hi
    subst hv hk hi
    rfl

lemma key (hR : 2 ≤ R) (s : ℕ) :
    (s + 1) * (Ex R (s + 1)).card ≤ (R - 1) * (lambdaSet R s).card := by
  have h1 : (s + 1) * (Ex R (s + 1)).card = ∑ v ∈ Ex R (s + 1), tailWeight v := by
    have : ∑ v ∈ Ex R (s + 1), tailWeight v = ∑ v ∈ Ex R (s + 1), (s + 1) :=
      Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1]
  unfold tailWeight
  rw [Finset.sum_comm]
  calc ∑ y : Fin (R - 1), ∑ x ∈ Ex R (s + 1), ((y : ℕ) + 1) * x y
      = ∑ y : Fin (R - 1), ((y : ℕ) + 1) * ∑ x ∈ Ex R (s + 1), x y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ∑ y : Fin (R - 1), (lambdaSet R s).card :=
        Finset.sum_le_sum (fun y _ => key_j hR s y)
    _ = (R - 1) * (lambdaSet R s).card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma growth_step (hR : 2 ≤ R) (W s : ℕ) (hW : 1 ≤ W) (hs : W ≤ s) :
    ((lambdaSet R (s + 1)).card : ℝ) ≤
      ((lambdaSet R s).card : ℝ) * Real.exp (((R : ℝ) - 1) / W) := by
  have h1 := card_succ (R := R) s
  have h2 := key hR s
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h3 : ((Ex R (s + 1)).card : ℝ) ≤ ((R : ℝ) - 1) / W * (lambdaSet R s).card := by
    have h2' : ((s : ℝ) + 1) * (Ex R (s + 1)).card ≤ ((R : ℝ) - 1) * (lambdaSet R s).card := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast at this
      rw [hR1] at this
      linarith
    have hsW : (W : ℝ) ≤ (s : ℝ) + 1 := by
      have : (W : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hE0 : (0 : ℝ) ≤ (Ex R (s + 1)).card := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hWpos]
    nlinarith
  have h4 : ((lambdaSet R (s + 1)).card : ℝ) ≤
      ((lambdaSet R s).card : ℝ) * (1 + ((R : ℝ) - 1) / W) := by
    rw [h1]
    push_cast
    nlinarith
  have h5 : 1 + ((R : ℝ) - 1) / W ≤ Real.exp (((R : ℝ) - 1) / W) := by
    have := Real.add_one_le_exp (((R : ℝ) - 1) / W)
    linarith
  have hL0 : (0 : ℝ) ≤ (lambdaSet R s).card := by positivity
  calc ((lambdaSet R (s + 1)).card : ℝ) ≤ ((lambdaSet R s).card : ℝ) * (1 + ((R : ℝ) - 1) / W) := h4
    _ ≤ ((lambdaSet R s).card : ℝ) * Real.exp (((R : ℝ) - 1) / W) :=
        mul_le_mul_of_nonneg_left h5 hL0

lemma growth (hR : 2 ≤ R) (W : ℕ) (hW : 1 ≤ W) (u : ℕ) :
    ((lambdaSet R (W + u)).card : ℝ) ≤
      ((lambdaSet R W).card : ℝ) * Real.exp (((R : ℝ) - 1) * u / W) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h := growth_step hR W (W + u) hW (by omega)
    rw [show W + (u + 1) = W + u + 1 by ring]
    calc ((lambdaSet R (W + u + 1)).card : ℝ)
        ≤ ((lambdaSet R (W + u)).card : ℝ) * Real.exp (((R : ℝ) - 1) / W) := h
      _ ≤ ((lambdaSet R W).card : ℝ) * Real.exp (((R : ℝ) - 1) * u / W) *
            Real.exp (((R : ℝ) - 1) / W) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = ((lambdaSet R W).card : ℝ) * Real.exp (((R : ℝ) - 1) * ((u + 1 : ℕ) : ℝ) / W) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

section Mean

lemma wt_update (v : Fin (R - 1) → ℕ) (j : Fin (R - 1)) (t : ℕ) :
    (tailWeight (Function.update v j t) : ℤ) = tailWeight v - ((j : ℕ) + 1) * v j + ((j : ℕ) + 1) * t := by
  unfold tailWeight
  push_cast
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [Function.update_self]
  have : ∑ x ∈ Finset.univ.erase j, (((x : ℕ) : ℤ) + 1) * ((Function.update v j t x : ℕ) : ℤ) =
      ∑ x ∈ Finset.univ.erase j, (((x : ℕ) : ℤ) + 1) * ((v x : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

/-- Budget available for coordinate `j`. -/
def Bud (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) : ℕ := W - tailWeight v + ((j : ℕ) + 1) * v j

def Kj (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) : ℕ := Bud W j v / ((j : ℕ) + 1)

def sig (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) : Fin (R - 1) → ℕ :=
  Function.update v j (Kj W j v - v j)

lemma vj_le_K (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) : v j ≤ Kj W j v := by
  unfold Kj Bud
  rw [Nat.le_div_iff_mul_le (by omega : 0 < (j : ℕ) + 1)]
  rw [mul_comm]
  omega

lemma K_mul_le (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) :
    ((j : ℕ) + 1) * Kj W j v ≤ Bud W j v := by
  unfold Kj
  rw [mul_comm]
  exact Nat.div_mul_le_self _ _

lemma sig_mem (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (hv : v ∈ lambdaSet R W) :
    sig W j v ∈ lambdaSet R W := by
  rw [mem_lambdaSet] at hv ⊢
  have h1 := wt_update v j (Kj W j v - v j)
  have h2 := K_mul_le W j v
  have h3 := vj_le_K W j v
  unfold Bud at h2
  unfold sig
  have : (tailWeight (Function.update v j (Kj W j v - v j)) : ℤ) ≤ W := by
    rw [h1]
    push_cast [Nat.cast_sub h3]
    have h2' : (((j : ℕ) + 1 : ℕ) : ℤ) * (Kj W j v : ℤ) ≤ ((W - tailWeight v + ((j : ℕ) + 1) * v j : ℕ) : ℤ) := by
      exact_mod_cast h2
    push_cast [Nat.cast_sub hv] at h2'
    nlinarith
  exact_mod_cast this

lemma bud_sig (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (hv : v ∈ lambdaSet R W) :
    Bud W j (sig W j v) = Bud W j v := by
  have hm := sig_mem W j v hv
  rw [mem_lambdaSet] at hv hm
  have h1 := wt_update v j (Kj W j v - v j)
  have h3 := vj_le_K W j v
  unfold sig at hm ⊢
  unfold Bud
  rw [Function.update_self]
  have : ((W - tailWeight (Function.update v j (Kj W j v - v j)) +
      ((j : ℕ) + 1) * (Kj W j v - v j) : ℕ) : ℤ) = ((W - tailWeight v + ((j : ℕ) + 1) * v j : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hm, Nat.cast_sub hv, Nat.cast_sub h3]
    rw [h1]
    push_cast [Nat.cast_sub h3]
    ring
  exact_mod_cast this

lemma sig_sig (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (hv : v ∈ lambdaSet R W) :
    sig W j (sig W j v) = v := by
  have hb := bud_sig W j v hv
  have h3 := vj_le_K W j v
  have hK : Kj W j (sig W j v) = Kj W j v := by unfold Kj; rw [hb]
  unfold sig at hK ⊢
  rw [hK, Function.update_self, Function.update_idem]
  have : Kj W j v - (Kj W j v - v j) = v j := by omega
  rw [this, Function.update_eq_self]

/-- `f(v) = x₀(v) - (j+1) v_j`. -/
def fj (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) : ℤ :=
  ((W : ℤ) - tailWeight v) - ((j : ℕ) + 1) * v j

lemma fj_pair (W : ℕ) (j : Fin (R - 1)) (v : Fin (R - 1) → ℕ) (hv : v ∈ lambdaSet R W) :
    fj W j v + fj W j (sig W j v) = 2 * ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ) := by
  have hm := sig_mem W j v hv
  rw [mem_lambdaSet] at hv hm
  have h1 := wt_update v j (Kj W j v - v j)
  have h3 := vj_le_K W j v
  have hmod := Nat.mod_add_div (Bud W j v) ((j : ℕ) + 1)
  unfold fj sig
  rw [Function.update_self, h1]
  have hB : ((Bud W j v : ℕ) : ℤ) = (W : ℤ) - tailWeight v + ((j : ℕ) + 1) * v j := by
    unfold Bud
    push_cast [Nat.cast_sub hv]
    ring
  have hmod' : ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ) + ((j : ℕ) + 1) * (Kj W j v : ℤ) =
      (Bud W j v : ℤ) := by
    unfold Kj
    exact_mod_cast hmod
  push_cast [Nat.cast_sub h3]
  push_cast at hmod'
  linarith [hB, hmod']

lemma sum_fj (W : ℕ) (j : Fin (R - 1)) :
    ∑ v ∈ lambdaSet R W, fj W j v = ∑ v ∈ lambdaSet R W, ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ) := by
  have hswap : ∑ v ∈ lambdaSet R W, fj W j (sig W j v) = ∑ v ∈ lambdaSet R W, fj W j v := by
    apply Finset.sum_nbij' (sig W j) (sig W j)
    · intro a ha; exact sig_mem W j a ha
    · intro a ha; exact sig_mem W j a ha
    · intro a ha; exact sig_sig W j a ha
    · intro a ha; exact sig_sig W j a ha
    · intro a ha; rfl
  have h2 : ∑ v ∈ lambdaSet R W, (fj W j v + fj W j (sig W j v)) =
      ∑ v ∈ lambdaSet R W, 2 * ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ) :=
    Finset.sum_congr rfl (fun v hv => fj_pair W j v hv)
  rw [Finset.sum_add_distrib, hswap, ← Finset.mul_sum] at h2
  linarith

lemma fj_bounds (W : ℕ) (j : Fin (R - 1)) :
    0 ≤ ∑ v ∈ lambdaSet R W, fj W j v ∧
      ∑ v ∈ lambdaSet R W, fj W j v ≤ (j : ℕ) * (lambdaSet R W).card := by
  rw [sum_fj]
  constructor
  · positivity
  · have : ∀ v ∈ lambdaSet R W, ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ) ≤ (j : ℕ) := by
      intro v _
      have := Nat.mod_lt (Bud W j v) (by omega : 0 < (j : ℕ) + 1)
      have : Bud W j v % ((j : ℕ) + 1) ≤ (j : ℕ) := by omega
      exact_mod_cast this
    calc ∑ v ∈ lambdaSet R W, ((Bud W j v % ((j : ℕ) + 1) : ℕ) : ℤ)
        ≤ ∑ v ∈ lambdaSet R W, ((j : ℕ) : ℤ) := Finset.sum_le_sum this
      _ = (j : ℕ) * (lambdaSet R W).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Mean

section Agg

lemma sum_fj_eq (W : ℕ) (j : Fin (R - 1)) :
    ∑ v ∈ lambdaSet R W, fj W j v =
      (∑ v ∈ lambdaSet R W, ((W : ℤ) - tailWeight v)) - ((j : ℕ) + 1) * ∑ v ∈ lambdaSet R W, (v j : ℤ) := by
  unfold fj
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

lemma harm_eq (d : ℕ) : ∑ j : Fin d, (1 : ℝ) / ((j : ℕ) + 1) = (harmonic d : ℝ) := by
  rw [harmonic, Rat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((i : ℝ) + 1)) d]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma gauss (d : ℕ) : ∑ j : Fin d, ((j : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) d]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem mean_bound (hR : 2 ≤ R) (W : ℕ) :
    (∑ v ∈ lambdaSet R W, (absV v : ℝ)) ≤
      (harmonic (R - 1) : ℝ) * (((W : ℝ) * (lambdaSet R W).card +
        (lambdaSet R W).card * (((R : ℝ) - 1) * ((R : ℝ) - 2) / 2)) / R) := by
  set S := lambdaSet R W with hS
  set N : ℝ := (S.card : ℝ) with hN
  set X : ℝ := ∑ v ∈ S, ((W : ℝ) - tailWeight v) with hX
  have hV : ∀ j : Fin (R - 1), ((j : ℕ) + 1 : ℝ) * (∑ v ∈ S, (v j : ℝ)) ≤ X ∧
      X - ((j : ℕ) + 1 : ℝ) * (∑ v ∈ S, (v j : ℝ)) ≤ (j : ℕ) * N := by
    intro j
    obtain ⟨h1, h2⟩ := fj_bounds (R := R) W j
    rw [sum_fj_eq] at h1 h2
    have h1' : (0 : ℝ) ≤ ((∑ v ∈ S, ((W : ℤ) - tailWeight v) - ((j : ℕ) + 1) * ∑ v ∈ S, (v j : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((∑ v ∈ S, ((W : ℤ) - tailWeight v) - ((j : ℕ) + 1) * ∑ v ∈ S, (v j : ℤ) : ℤ) : ℝ) ≤
        (((j : ℕ) * S.card : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h1' h2'
    rw [← hX] at h1' h2'
    constructor <;> linarith
  have hXnn : 0 ≤ X := by
    rw [hX]
    apply Finset.sum_nonneg
    intro v hv
    rw [hS, mem_lambdaSet] at hv
    have : (tailWeight v : ℝ) ≤ W := by exact_mod_cast hv
    linarith
  -- total weight
  have hwt : ∑ v ∈ S, (tailWeight v : ℝ) = (W : ℝ) * N - X := by
    rw [hX, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hN]
    ring
  have htot : ∑ j : Fin (R - 1), ((j : ℕ) + 1 : ℝ) * (∑ v ∈ S, (v j : ℝ)) = (W : ℝ) * N - X := by
    rw [← hwt]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold tailWeight
    push_cast
    rfl
  have hd : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  -- bound on X
  have hXb : (R : ℝ) * X ≤ (W : ℝ) * N + N * (((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) := by
    have hsum : ∑ j : Fin (R - 1), (X - ((j : ℕ) + 1 : ℝ) * (∑ v ∈ S, (v j : ℝ))) ≤
        ∑ j : Fin (R - 1), ((j : ℕ) : ℝ) * N := Finset.sum_le_sum (fun j _ => (hV j).2)
    rw [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, gauss, hd] at hsum
    nlinarith
  -- mean
  have habs : ∑ v ∈ S, (absV v : ℝ) = ∑ j : Fin (R - 1), ∑ v ∈ S, (v j : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold absV
    push_cast
    rfl
  have hVj : ∀ j : Fin (R - 1), ∑ v ∈ S, (v j : ℝ) ≤ X * (1 / ((j : ℕ) + 1)) := by
    intro j
    have := (hV j).1
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  calc ∑ v ∈ S, (absV v : ℝ) = ∑ j : Fin (R - 1), ∑ v ∈ S, (v j : ℝ) := habs
    _ ≤ ∑ j : Fin (R - 1), X * (1 / ((j : ℕ) + 1)) := Finset.sum_le_sum (fun j _ => hVj j)
    _ = (harmonic (R - 1) : ℝ) * X := by rw [← Finset.mul_sum, harm_eq, mul_comm]
    _ ≤ (harmonic (R - 1) : ℝ) * (((W : ℝ) * N + N * (((R : ℝ) - 1) * ((R : ℝ) - 2) / 2)) / R) := by
        apply mul_le_mul_of_nonneg_left _ (by
          have : (0 : ℚ) ≤ harmonic (R - 1) := by
            unfold harmonic; positivity
          exact_mod_cast this)
        rw [le_div_iff₀ hR0]
        linarith

end Agg

section Final

lemma LambdaR_nat (R w : ℕ) : LambdaR R (w : ℤ) = (lambdaSet R w).card := by
  unfold LambdaR
  rw [if_neg (by omega), Int.toNat_natCast]

lemma zero_mem (R w : ℕ) : (0 : Fin (R - 1) → ℕ) ∈ lambdaSet R w := by
  rw [mem_lambdaSet]
  unfold tailWeight
  simp

end Final

end LC3

open LC3 in
theorem solution (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha : 1 < a) :
    let H : ℝ := Real.log (Real.exp 1 * R)
    let m : ℕ := ⌈(R : ℝ) * H ^ 2⌉₊
    let W : ℕ := ⌊a * R * m / H⌋₊
    (∀ b : ℕ, (LambdaR R ((W : ℤ) + b * m) : ℝ) ≤
      (Real.exp 1 * R) ^ ((b : ℝ) / a) * (LambdaR R W : ℝ)) ∧
    ((∑ v ∈ lambdaSet R W, (absV v : ℝ)) / ((lambdaSet R W).card : ℝ) ≤
      a * m + m / (2 * H)) ∧
    (∀ aPlus : ℝ, a < aPlus →
      ((aPlus - a - (2 * H)⁻¹) / aPlus) * (LambdaR R W : ℝ) ≤
        (((lambdaSet R W).filter fun v => absV v ≤ ⌈aPlus * m⌉₊).card : ℝ)) := by
  intro H m W
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hHdef : H = 1 + Real.log R := by
    show Real.log (Real.exp 1 * R) = _
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hH1 : 1 ≤ H := by rw [hHdef]; linarith
  have hH0 : 0 < H := by linarith
  have hmdef : (m : ℝ) ≥ (R : ℝ) * H ^ 2 := Nat.le_ceil _
  have hRH : (R : ℝ) * H ^ 2 ≥ 2 := by nlinarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hWdef : (W : ℝ) ≤ a * R * m / H := Nat.floor_le (by positivity)
  have hWlt : a * R * m / H < (W : ℝ) + 1 := Nat.lt_floor_add_one _
  have hamH : H ≤ a * m := by nlinarith
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ a * R * m / H := by
      rw [le_div_iff₀ hH0]
      nlinarith
    have : 1 ≤ ⌊a * R * m / H⌋₊ := Nat.le_floor (by exact_mod_cast this)
    exact this
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW1
  have hii : (∑ v ∈ lambdaSet R W, (absV v : ℝ)) / ((lambdaSet R W).card : ℝ) ≤
      a * m + m / (2 * H) := by
    have hN : (0 : ℝ) < (lambdaSet R W).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, zero_mem R W⟩
    have hmb := mean_bound hR W
    have hharm : (harmonic (R - 1) : ℝ) ≤ H := by
      have := harmonic_le_one_add_log (R - 1)
      have h2 : Real.log ((R - 1 : ℕ) : ℝ) ≤ Real.log R := by
        apply Real.log_le_log
        · have : 1 ≤ R - 1 := by omega
          exact_mod_cast (show 0 < R - 1 by omega)
        · exact_mod_cast (Nat.sub_le R 1)
      rw [hHdef]
      linarith
    have hharm0 : (0 : ℝ) ≤ harmonic (R - 1) := by
      have : (0 : ℚ) ≤ harmonic (R - 1) := by unfold harmonic; positivity
      exact_mod_cast this
    rw [div_le_iff₀ hN]
    refine hmb.trans ?_
    set N : ℝ := ((lambdaSet R W).card : ℝ)
    have hR0 : (0 : ℝ) < R := by linarith
    have hQ : ((W : ℝ) * N + N * (((R : ℝ) - 1) * ((R : ℝ) - 2) / 2)) / R =
        N * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R) := by
      field_simp
    rw [hQ]
    have hQ0 : 0 ≤ ((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R := by
      apply div_nonneg _ hR0.le
      nlinarith
    have step1 : (harmonic (R - 1) : ℝ) * (N * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R)) ≤
        H * (N * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R)) :=
      mul_le_mul_of_nonneg_right hharm (by positivity)
    refine step1.trans ?_
    have step2 : H * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R) ≤ a * m + m / (2 * H) := by
      have e : H * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R) =
          H * W / R + H * (((R : ℝ) - 1) * ((R : ℝ) - 2)) / (2 * R) := by
        field_simp
      rw [e]
      have t1 : H * W / R ≤ a * m := by
        rw [div_le_iff₀ hR0]
        have := hWdef
        rw [le_div_iff₀ hH0] at this
        nlinarith
      have t2 : H * (((R : ℝ) - 1) * ((R : ℝ) - 2)) / (2 * R) ≤ m / (2 * H) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((R : ℝ) - 1) * ((R : ℝ) - 2) ≤ R * R := by nlinarith
        have h3 : H * (((R : ℝ) - 1) * ((R : ℝ) - 2)) * (2 * H) ≤ H * (R * R) * (2 * H) := by
          have : 0 ≤ H * (2 * H) := by positivity
          nlinarith
        nlinarith
      linarith
    calc H * (N * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R))
        = N * (H * (((W : ℝ) + ((R : ℝ) - 1) * ((R : ℝ) - 2) / 2) / R)) := by ring
      _ ≤ N * (a * m + m / (2 * H)) := mul_le_mul_of_nonneg_left step2 hN.le
      _ = (a * m + m / (2 * H)) * N := by ring
  have hNpos : (0 : ℝ) < (lambdaSet R W).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, zero_mem R W⟩
  refine ⟨?_, hii, ?_⟩
  · -- growth
    intro b
    have e1 : ((W : ℤ) + (b : ℤ) * (m : ℤ)) = ((W + b * m : ℕ) : ℤ) := by push_cast; ring
    rw [e1, LambdaR_nat, LambdaR_nat]
    have hg := growth hR W hW1 (b * m)
    refine hg.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    show ((R : ℝ) - 1) * ((b * m : ℕ) : ℝ) / W ≤ Real.log (Real.exp 1 * R) * ((b : ℝ) / a)
    change ((R : ℝ) - 1) * ((b * m : ℕ) : ℝ) / W ≤ H * ((b : ℝ) / a)
    push_cast
    have hb : (0 : ℝ) ≤ b := by positivity
    have hHW : a * (((R : ℝ) - 1) * m) ≤ H * W := by
      have := hWlt
      rw [div_lt_iff₀ hH0] at this
      nlinarith
    rw [div_le_iff₀ hWpos]
    have : H * ((b : ℝ) / a) * W = b * (H * W) / a := by ring
    rw [this, le_div_iff₀ (by linarith)]
    nlinarith
  · -- retained fraction (Markov)
    intro aPlus haP
    have haP0 : 0 < aPlus := by linarith
    rw [LambdaR_nat]
    set S := lambdaSet R W with hS
    set T := ⌈aPlus * m⌉₊ with hT
    set N : ℝ := (S.card : ℝ) with hN
    have hTge : aPlus * m ≤ (T : ℝ) := Nat.le_ceil _
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => absV v ≤ T)
    have hbad : ((S.filter fun v => ¬ absV v ≤ T).card : ℝ) * ((T : ℝ) + 1) ≤
        ∑ v ∈ S, (absV v : ℝ) := by
      calc ((S.filter fun v => ¬ absV v ≤ T).card : ℝ) * ((T : ℝ) + 1)
          = ∑ v ∈ S.filter (fun v => ¬ absV v ≤ T), ((T : ℝ) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ S.filter (fun v => ¬ absV v ≤ T), (absV v : ℝ) := by
            apply Finset.sum_le_sum
            intro v hv
            rw [Finset.mem_filter] at hv
            have : T + 1 ≤ absV v := by omega
            exact_mod_cast this
        _ ≤ ∑ v ∈ S, (absV v : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun v _ _ => by positivity)
    have hsum : ∑ v ∈ S, (absV v : ℝ) ≤ (a * m + m / (2 * H)) * N := by
      have := hii
      rw [div_le_iff₀ hNpos] at this
      exact this
    set Bd : ℝ := ((S.filter fun v => ¬ absV v ≤ T).card : ℝ) with hBd
    set Gd : ℝ := ((S.filter fun v => absV v ≤ T).card : ℝ) with hGd
    have hGB : Gd + Bd = N := by
      rw [hGd, hBd, hN]
      exact_mod_cast hsplit
    have hBd0 : 0 ≤ Bd := by positivity
    have hm0 : (0 : ℝ) < m := by linarith
    have hB : Bd * (aPlus * m) ≤ (a * m + m / (2 * H)) * N := by
      have : Bd * (aPlus * m) ≤ Bd * ((T : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ hBd0
        linarith
      linarith
    have hB' : Bd * aPlus ≤ (a + (2 * H)⁻¹) * N := by
      have e : (a * m + m / (2 * H)) * N = m * ((a + (2 * H)⁻¹) * N) := by
        field_simp
      rw [e] at hB
      have : m * (Bd * aPlus) ≤ m * ((a + (2 * H)⁻¹) * N) := by linarith
      exact le_of_mul_le_mul_left this hm0
    rw [div_mul_eq_mul_div, div_le_iff₀ haP0]
    have hG : Gd * aPlus = N * aPlus - Bd * aPlus := by
      have : Gd = N - Bd := by linarith
      rw [this]
      ring
    have hfin : (aPlus - a - (2 * H)⁻¹) * N = N * aPlus - (a + (2 * H)⁻¹) * N := by ring
    rw [hfin, hG]
    linarith
