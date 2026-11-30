-- Prove2me | solution 1 for LeeYangGap.SpectralGap.reflection_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:38.706197+00:00
-- url     : https://prove2.me/submissions/0caf055b-9aa3-4972-98a0-c546c1537162

import Mathlib
import Theorems.hex_5f.hex_96.Thm_LeeYangGap_SpectralGap_trotterPartition_eval
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace RVaux

abbrev RPath (n M : ℕ) := Fin M → Config n

def mono {n M : ℕ} (w : LayerVariables n M) (x : RPath n M) : ℂ :=
  ∏ m : Fin M, ∏ i : Fin n, w (i, m) ^ (x m i).val

def eps {n M : ℕ} (S : Finset (Fin n)) (j : ℕ) (x : RPath n M) : ℂ :=
  ∏ m : Fin M, ∏ i : Fin n, (if i ∈ S ∧ m.val = j then (-1 : ℂ) ^ (x m i).val else 1)

def ld {n : ℕ} (a : Config n) : ℕ := ∑ i : Fin n, (a i).val

def deg {n M : ℕ} (x : RPath n M) : ℕ := ∑ m : Fin M, ld (x m)

def cw {n M : ℕ} (Q : QOp n) (x : RPath n M) : ℂ := ∏ m : Fin M, Q (x m) (x (nextLayer m))

lemma mono_reflect {n M : ℕ} (S : Finset (Fin n)) (j : ℕ) (y : LayerVariables n M)
    (x : RPath n M) : mono (reflectLayer S j y) x = eps S j x * mono y x := by
  unfold mono eps reflectLayer
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ S ∧ m.val = j
  · have h' : (i, m).1 ∈ S ∧ (i, m).2.val = j := h
    rw [if_pos h', if_pos h, neg_pow]
  · have h' : ¬ ((i, m).1 ∈ S ∧ (i, m).2.val = j) := h
    rw [if_neg h', if_neg h, one_mul]

lemma mono_smul {n M : ℕ} (z : ℂ) (w : LayerVariables n M) (x : RPath n M) :
    mono (fun l => z * w l) x = z ^ deg x * mono w x := by
  unfold mono deg ld
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma Z_eq {n M : ℕ} (B : System n) (β : ℝ) (hM : 1 ≤ M) (y : LayerVariables n M) :
    trotterPartition B β M y =
      ∑ x : RPath n M, cw ((layerL B (stepSize β M))ᴴ * layerL B (stepSize β M)) x * mono y x := by
  rw [trotterPartition_eval B β M hM y]
  unfold partitionPolynomial
  simp [cw, mono, Finset.prod_mul_distrib]

/-- used layers of a pair -/
def U {n M : ℕ} (p : RPath n M × RPath n M) : Finset (Fin M) :=
  Finset.univ.filter (fun m => p.1 m ≠ 0 ∨ p.2 m ≠ 0)

def inB {M : ℕ} (Us : Finset (Fin M)) (k : ℕ) (m : Fin M) : Prop :=
  ∀ j : Fin M, ((m.val ≤ j.val ∧ j.val ≤ k) ∨ (k ≤ j.val ∧ j.val ≤ m.val)) → j ∈ Us

def Bset {M : ℕ} (Us : Finset (Fin M)) (k : ℕ) : Finset (Fin M) := by
  classical exact Finset.univ.filter (fun m => inB Us k m)

def ex {n M : ℕ} (Bs : Finset (Fin M)) (p : RPath n M × RPath n M) : RPath n M × RPath n M :=
  (fun m => if m ∈ Bs then p.2 m else p.1 m, fun m => if m ∈ Bs then p.1 m else p.2 m)

lemma U_ex {n M : ℕ} (Bs : Finset (Fin M)) (p : RPath n M × RPath n M) : U (ex Bs p) = U p := by
  ext m
  by_cases hm : m ∈ Bs <;> simp [U, ex, hm, or_comm]

lemma ex_ex {n M : ℕ} (Bs : Finset (Fin M)) (p : RPath n M × RPath n M) : ex Bs (ex Bs p) = p := by
  obtain ⟨x, x'⟩ := p
  simp only [ex, Prod.mk.injEq]
  constructor <;> funext m <;> split_ifs <;> rfl

lemma deg_ex {n M : ℕ} (Bs : Finset (Fin M)) (p : RPath n M × RPath n M) :
    deg (ex Bs p).1 + deg (ex Bs p).2 = deg p.1 + deg p.2 := by
  unfold deg
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [ex]; split_ifs <;> omega

lemma cw_ex {n M : ℕ} (Q : QOp n) (Bs : Finset (Fin M)) (p : RPath n M × RPath n M)
    (htr : ∀ m, (m ∈ Bs ↔ nextLayer m ∈ Bs) ∨ p.1 m = p.2 m ∨
      p.1 (nextLayer m) = p.2 (nextLayer m)) :
    cw Q (ex Bs p).1 * cw Q (ex Bs p).2 = cw Q p.1 * cw Q p.2 := by
  unfold cw
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  simp only [ex]
  rcases htr m with h | h | h
  · by_cases hm : m ∈ Bs
    · have hn : nextLayer m ∈ Bs := h.1 hm
      simp only [hm, hn, if_true]; ring
    · have hn : nextLayer m ∉ Bs := fun hn => hm (h.2 hn)
      simp only [hm, hn, if_false]
  · by_cases hm : m ∈ Bs <;> by_cases hn : nextLayer m ∈ Bs <;>
      simp only [hm, hn, if_true, if_false, h] <;> ring
  · by_cases hm : m ∈ Bs <;> by_cases hn : nextLayer m ∈ Bs <;>
      simp only [hm, hn, if_true, if_false, h] <;> ring

lemma mono_ex {n M : ℕ} (w : LayerVariables n M) (Bs : Finset (Fin M))
    (p : RPath n M × RPath n M) :
    mono w (ex Bs p).1 * mono w (ex Bs p).2 = mono w p.1 * mono w p.2 := by
  unfold mono
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  simp only [ex]
  split_ifs <;> ring

lemma eps_ex1 {n M : ℕ} (S : Finset (Fin n)) (j : ℕ) (Bs : Finset (Fin M))
    (p : RPath n M × RPath n M) (h : ∀ m : Fin M, m.val = j → m ∉ Bs ∨ p.1 m = p.2 m) :
    eps S j (ex Bs p).1 = eps S j p.1 := by
  unfold eps
  refine Finset.prod_congr rfl (fun m _ => ?_)
  by_cases hm : m.val = j
  · have : (ex Bs p).1 m = p.1 m := by
      simp only [ex]
      rcases h m hm with h' | h'
      · simp [h']
      · split_ifs <;> simp [h']
    rw [this]
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [hm]

lemma eps_ex2 {n M : ℕ} (S : Finset (Fin n)) (j : ℕ) (Bs : Finset (Fin M))
    (p : RPath n M × RPath n M) (h : ∀ m : Fin M, m.val = j → m ∈ Bs ∨ p.1 m = p.2 m) :
    eps S j (ex Bs p).1 = eps S j p.2 ∧ eps S j (ex Bs p).2 = eps S j p.1 := by
  unfold eps
  constructor
  · refine Finset.prod_congr rfl (fun m _ => ?_)
    by_cases hm : m.val = j
    · have : (ex Bs p).1 m = p.2 m := by
        simp only [ex]
        rcases h m hm with h' | h'
        · simp [h']
        · split_ifs <;> simp [h']
      rw [this]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [hm]
  · refine Finset.prod_congr rfl (fun m _ => ?_)
    by_cases hm : m.val = j
    · have : (ex Bs p).2 m = p.1 m := by
        simp only [ex]
        rcases h m hm with h' | h'
        · simp [h']
        · split_ifs <;> simp [h']
      rw [this]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [hm]

def G {n M : ℕ} (Q : QOp n) (S : Finset (Fin n)) (k : ℕ) (w : LayerVariables n M)
    (p : RPath n M × RPath n M) : ℂ :=
  cw Q p.1 * cw Q p.2 * mono w p.1 * mono w p.2 * eps S 0 p.1 * (eps S k p.1 - eps S k p.2)

lemma G_ex {n M : ℕ} (Q : QOp n) (S : Finset (Fin n)) (k : ℕ) (w : LayerVariables n M)
    (Bs : Finset (Fin M)) (p : RPath n M × RPath n M)
    (htr : ∀ m, (m ∈ Bs ↔ nextLayer m ∈ Bs) ∨ p.1 m = p.2 m ∨
      p.1 (nextLayer m) = p.2 (nextLayer m))
    (h0 : ∀ m : Fin M, m.val = 0 → m ∉ Bs ∨ p.1 m = p.2 m)
    (hk : ∀ m : Fin M, m.val = k → m ∈ Bs ∨ p.1 m = p.2 m) :
    G Q S k w (ex Bs p) = - G Q S k w p := by
  unfold G
  rw [eps_ex1 S 0 Bs p h0, (eps_ex2 S k Bs p hk).1, (eps_ex2 S k Bs p hk).2]
  have hc := cw_ex Q Bs p htr
  have hm := mono_ex w Bs p
  calc _ = (cw Q (ex Bs p).1 * cw Q (ex Bs p).2) * (mono w (ex Bs p).1 * mono w (ex Bs p).2) *
        (eps S 0 p.1 * (eps S k p.2 - eps S k p.1)) := by ring
    _ = (cw Q p.1 * cw Q p.2) * (mono w p.1 * mono w p.2) *
        (eps S 0 p.1 * (eps S k p.2 - eps S k p.1)) := by rw [hc, hm]
    _ = _ := by ring

lemma ld_pos {n : ℕ} (a : Config n) (ha : a ≠ 0) : 1 ≤ ld a := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc; push Not at hc; exact ha (funext hc)
  have h1 : (a i).val = 1 := by
    have := (a i).isLt; have : (a i).val ≠ 0 := fun h => hi (Fin.ext h); omega
  unfold ld
  calc 1 = (a i).val := h1.symm
    _ ≤ ∑ j, (a j).val := Finset.single_le_sum (f := fun j => (a j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

lemma card_U_le {n M : ℕ} (p : RPath n M × RPath n M) : (U p).card ≤ deg p.1 + deg p.2 := by
  unfold deg
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  calc ∑ m ∈ U p, 1 ≤ ∑ m ∈ U p, (ld (p.1 m) + ld (p.2 m)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with h | h
        · have := ld_pos _ h; omega
        · have := ld_pos _ h; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)

lemma not_U {n M : ℕ} (p : RPath n M × RPath n M) (m : Fin M) (hm : m ∉ U p) : p.1 m = p.2 m := by
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hm
  rw [hm.1, hm.2]

lemma card_ge {M : ℕ} (Us : Finset (Fin M)) (a b : ℕ) (hb : b < M)
    (h : ∀ j : Fin M, a ≤ j.val → j.val ≤ b → j ∈ Us) : b + 1 - a ≤ Us.card := by
  have hsub : Finset.Icc a b ⊆ Us.image Fin.val := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_image.2 ⟨⟨j, by omega⟩, h _ hj.1 hj.2, rfl⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  exact this.trans Finset.card_image_le

lemma card_ge' {M : ℕ} (Us : Finset (Fin M)) (a b : ℕ) (ha : 1 ≤ a) (hb : b < M)
    (h : ∀ j : Fin M, a ≤ j.val → j.val ≤ b → j ∈ Us) (h0 : ∀ j : Fin M, j.val = 0 → j ∈ Us)
    (hM : 0 < M) : b + 2 - a ≤ Us.card := by
  have hsub : insert 0 (Finset.Icc a b) ⊆ Us.image Fin.val := by
    intro j hj
    rw [Finset.mem_insert, Finset.mem_Icc] at hj
    rcases hj with hj | hj
    · exact Finset.mem_image.2 ⟨⟨0, hM⟩, h0 _ rfl, hj.symm⟩
    · exact Finset.mem_image.2 ⟨⟨j, by omega⟩, h _ hj.1 hj.2, rfl⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; omega), Nat.card_Icc] at this
  have := this.trans Finset.card_image_le
  omega

lemma next_val {M : ℕ} (m : Fin M) : (nextLayer m).val = (m.val + 1) % M := rfl

lemma small_conds {n M : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (p : RPath n M × RPath n M)
    (hp : deg p.1 + deg p.2 < layerDistance M k) :
    (∀ m, (m ∈ Bset (U p) k ↔ nextLayer m ∈ Bset (U p) k) ∨ p.1 m = p.2 m ∨
      p.1 (nextLayer m) = p.2 (nextLayer m)) ∧
    (∀ m : Fin M, m.val = 0 → m ∉ Bset (U p) k ∨ p.1 m = p.2 m) ∧
    (∀ m : Fin M, m.val = k → m ∈ Bset (U p) k ∨ p.1 m = p.2 m) := by
  have hc := card_U_le p
  have hd : layerDistance M k = min k (M - k) + 1 := rfl
  have hck : (U p).card ≤ k := by omega
  have hcMk : (U p).card ≤ M - k := by omega
  have memB : ∀ m, m ∈ Bset (U p) k ↔ inB (U p) k m := by
    intro m; simp [Bset]
  -- 0-layer never in B
  have h0B : ∀ m : Fin M, m.val = 0 → m ∉ Bset (U p) k := by
    intro m hm hmB
    rw [memB] at hmB
    have := card_ge (U p) 0 k hkM (fun j _ hj => hmB j (Or.inl ⟨by omega, hj⟩))
    omega
  refine ⟨?_, fun m hm => Or.inl (h0B m hm), ?_⟩
  · intro m
    by_cases hwrap : m.val + 1 < M
    · have hnv : (nextLayer m).val = m.val + 1 := by rw [next_val, Nat.mod_eq_of_lt hwrap]
      by_cases hm : m ∈ Bset (U p) k <;> by_cases hn : nextLayer m ∈ Bset (U p) k
      · exact Or.inl (iff_of_true hm hn)
      · -- next not used
        right; right
        apply not_U
        intro hnU
        apply hn; rw [memB]; rw [memB] at hm
        intro j hj
        by_cases hjn : j = nextLayer m
        · rw [hjn]; exact hnU
        · have : j.val ≠ m.val + 1 := fun h => hjn (Fin.ext (by rw [hnv]; exact h))
          exact hm j (by omega)
      · right; left
        apply not_U
        intro hmU
        apply hm; rw [memB]; rw [memB] at hn
        intro j hj
        by_cases hjm : j = m
        · rw [hjm]; exact hmU
        · have : j.val ≠ m.val := fun h => hjm (Fin.ext h)
          exact hn j (by omega)
      · exact Or.inl (iff_of_false hm hn)
    · have hmv : m.val = M - 1 := by have := m.isLt; omega
      have hnv : (nextLayer m).val = 0 := by
        rw [next_val]; have : m.val + 1 = M := by omega
        rw [this, Nat.mod_self]
      have hn := h0B _ hnv
      by_cases hm : m ∈ Bset (U p) k
      · right; right
        apply not_U
        intro hnU
        rw [memB] at hm
        have := card_ge' (U p) k (M - 1) hk (by omega)
          (fun j hj1 hj2 => hm j (Or.inr ⟨hj1, by omega⟩))
          (fun j hj => by
            have : j = nextLayer m := Fin.ext (by rw [hj, hnv])
            rw [this]; exact hnU) (by omega)
        omega
      · exact Or.inl (iff_of_false hm hn)
  · intro m hm
    by_cases hmU : m ∈ U p
    · left; rw [memB]
      intro j hj
      have : j = m := Fin.ext (by omega)
      rw [this]; exact hmU
    · right; exact not_U p m hmU

def ι {n M : ℕ} (k : ℕ) (p : RPath n M × RPath n M) : RPath n M × RPath n M :=
  ex (Bset (U p) k) p

lemma ι_ι {n M : ℕ} (k : ℕ) (p : RPath n M × RPath n M) : ι k (ι k p) = p := by
  unfold ι
  rw [U_ex, ex_ex]

lemma small_sum_zero {n M : ℕ} (Q : QOp n) (S : Finset (Fin n)) (k : ℕ) (hk : 1 ≤ k)
    (hkM : k < M) (w : LayerVariables n M) (z : ℂ) :
    ∑ p ∈ Finset.univ.filter (fun p : RPath n M × RPath n M =>
        deg p.1 + deg p.2 < layerDistance M k),
      G Q S k w p * z ^ (deg p.1 + deg p.2) = 0 := by
  have key : ∀ p : RPath n M × RPath n M, deg p.1 + deg p.2 < layerDistance M k →
      G Q S k w (ι k p) * z ^ (deg (ι k p).1 + deg (ι k p).2) =
        - (G Q S k w p * z ^ (deg p.1 + deg p.2)) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := small_conds k hk hkM p hp
    unfold ι
    rw [deg_ex, G_ex Q S k w _ p h1 h2 h3]
    ring
  refine Finset.sum_involution (fun p _ => ι k p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [key p hp]; ring
  · intro p hp hne heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have := key p hp
    rw [heq] at this
    apply hne
    have h2 : (2 : ℂ) * (G Q S k w p * z ^ (deg p.1 + deg p.2)) = 0 := by
      linear_combination this
    simpa using h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    unfold ι; rw [deg_ex]; exact hp
  · intro p _
    exact ι_ι k p

end RVaux

open RVaux in
theorem solution {n : ℕ} (B : System n) (β : ℝ) (S : Finset (Fin n)) (M : ℕ)
    (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (w : LayerVariables n M) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ,
      trotterPartition B β M (reflectLayer S 0 (reflectLayer S k (fun l => z * w l))) *
          trotterPartition B β M (fun l => z * w l) -
        trotterPartition B β M (reflectLayer S 0 (fun l => z * w l)) *
          trotterPartition B β M (reflectLayer S k (fun l => z * w l)) =
        z ^ layerDistance M k * q.eval z := by
  classical
  set Q := (layerL B (stepSize β M))ᴴ * layerL B (stepSize β M) with hQ
  set d := layerDistance M k with hd
  let big := Finset.univ.filter (fun p : RPath n M × RPath n M => ¬ (deg p.1 + deg p.2 < d))
  refine ⟨∑ p ∈ big, Polynomial.C (G Q S k w p) * Polynomial.X ^ (deg p.1 + deg p.2 - d), ?_⟩
  intro z
  have hM1 : 1 ≤ M := by omega
  -- expansion
  have hexp : trotterPartition B β M (reflectLayer S 0 (reflectLayer S k (fun l => z * w l))) *
          trotterPartition B β M (fun l => z * w l) -
        trotterPartition B β M (reflectLayer S 0 (fun l => z * w l)) *
          trotterPartition B β M (reflectLayer S k (fun l => z * w l)) =
      ∑ p : RPath n M × RPath n M, G Q S k w p * z ^ (deg p.1 + deg p.2) := by
    simp only [Z_eq B β hM1, mono_reflect, mono_smul]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    simp only [G, pow_add]
    ring
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : RPath n M × RPath n M => deg p.1 + deg p.2 < d)]
  rw [small_sum_zero Q S k hk hkM w z, zero_add]
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' : d ≤ deg p.1 + deg p.2 := by
    have := (Finset.mem_filter.1 hp).2; omega
  have : z ^ (deg p.1 + deg p.2) = z ^ d * z ^ (deg p.1 + deg p.2 - d) := by
    rw [← pow_add]; congr 1; omega
  rw [this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
