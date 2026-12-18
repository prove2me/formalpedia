-- Prove2me | solution 1 for InterferenceDecision.bd_path_marginal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:36.650865+00:00
-- url     : https://prove2.me/submissions/fccaaf85-18e5-4b7c-ae0a-6919cc1bcc82

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

/-- extend a Fin-vector to ℕ by 0 -/
def extv (v : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := if h : j < K + 1 then v ⟨j, h⟩ else 0

@[simp] lemma extv_coe (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : extv v m = v m := by
  simp [extv, m.isLt]

lemma extv_of_gt (v : Fin (K + 1) → ℝ) (j : ℕ) (hj : K < j) : extv v j = 0 := by
  simp [extv]; omega

lemma sum_fin_eq (g : ℕ → ℝ) : ∑ m : Fin (K + 1), g m = ∑ m ∈ range (K + 1), g m :=
  Fin.sum_univ_eq_sum_range g (K + 1)

/-- natural-index interarrival kernel -/
noncomputable def Mn (lam : ℝ) (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then (∏ κ ∈ Ioc k m, t κ / (lam + t κ)) * (lam / (lam + t k)) else 0

lemma interKernel_eq (P : Platform K) (m k : Fin (K + 1)) :
    P.interKernel m k = Mn P.lam (extv P.tau) m k := by
  unfold Platform.interKernel Mn
  have hle : (k ≤ m) ↔ ((k : ℕ) ≤ m) := Fin.le_iff_val_le_val
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (hle.1 h), extv_coe]
    congr 1
    refine Finset.prod_bij (fun κ _ => (κ : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_Ioc]
      exact ⟨hκ.1, hκ.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.lt_def.2 hb.1, Fin.le_iff_val_le_val.2 hb.2⟩
    · intro κ _; simp
  · rw [if_neg h, if_neg (fun h' => h (hle.2 h'))]

section nat
variable (lam : ℝ) (t : ℕ → ℝ)

lemma Mn_gt {m k : ℕ} (h : m < k) : Mn lam t m k = 0 := by
  simp [Mn]; omega

lemma Mn_self (m : ℕ) : Mn lam t m m = lam / (lam + t m) := by
  simp [Mn]

lemma Mn_succ {m k : ℕ} (h : k ≤ m) :
    Mn lam t (m + 1) k = t (m + 1) / (lam + t (m + 1)) * Mn lam t m k := by
  simp only [Mn, if_pos h, if_pos (Nat.le_succ_of_le h), Finset.prod_Ioc_succ_top h]
  ring

lemma Mn_nonneg (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (m k : ℕ) : 0 ≤ Mn lam t m k := by
  unfold Mn
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg; intro κ _
      exact div_nonneg (ht κ) (by linarith [ht κ])
    · exact div_nonneg hl.le (by linarith [ht k])
  · rfl

lemma Mn_rowsum (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), Mn lam t m k = 1 := by
  induction m with
  | zero => simp [Mn, ht0, hl.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Mn_self]
    rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
      ← Finset.mul_sum, ih]
    have : lam + t (m + 1) ≠ 0 := by linarith [ht (m + 1)]
    field_simp
    ring

/-- the telescoping identity behind PASTA -/
lemma pasta_nat (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (π a : ℕ → ℝ)
    (ha : ∀ m, lam * a m = lam * π m + π m * t m - π (m + 1) * t (m + 1)) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n + 1), lam * a m * Mn lam t m k =
      if n < k then 0 else lam * π k - lam / (lam + t k) * (π (n + 1) * t (n + 1)) *
        ∏ κ ∈ Ioc k n, t κ / (lam + t κ) := by
  have hpos : ∀ j, lam + t j ≠ 0 := fun j => by linarith [ht j]
  intro n
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Mn_self, lt_irrefl, if_false, Finset.Ioc_self, Finset.prod_empty, mul_one, ha]
      have := hpos 0
      field_simp
      try ring
    · rw [Mn_gt lam t hk, if_pos hk]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy (n + 1) k with h | h | h
    · rw [if_pos (by omega), if_pos h, Mn_gt lam t h]; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl _), Mn_self, Finset.Ioc_self, Finset.prod_empty, ha]
      have := hpos (n + 1)
      field_simp
      try ring
    · rw [if_neg (by omega), if_neg (by omega), Mn_succ lam t (by omega),
        Finset.prod_Ioc_succ_top (by omega : k ≤ n)]
      have hn : k ≤ n := by omega
      simp only [Mn, if_pos hn]
      rw [ha]
      have h1 := hpos (n + 1)
      field_simp
      try ring

end nat

lemma bookStep_eq (ν q : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    Platform.bookStep ν q m = extv ν m * (1 - extv q m) +
      (if (m : ℕ) = 0 then 0 else extv ν ((m : ℕ) - 1) * extv q ((m : ℕ) - 1)) := by
  unfold Platform.bookStep
  by_cases h : m = 0
  · subst h; simp [extv]
  · have hm : (m : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    rw [if_neg h, if_neg hm, extv_coe, extv_coe]
    have : ((m - 1 : Fin (K + 1)) : ℕ) = (m : ℕ) - 1 := by
      rw [Fin.coe_sub_one, if_neg h]
    rw [← this, extv_coe, extv_coe]

end BSp


open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

lemma sum_snoc {A : Type*} [Fintype A] {n : ℕ} (f : (Fin (n + 1) → A) → ℝ) :
    ∑ x, f x = ∑ x' : Fin n → A, ∑ a, f (Fin.snoc x' a) := by
  rw [← (Fin.snocEquiv (fun _ => A)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma snoc_lt {A : Type*} {n k : ℕ} (x' : Fin n → A) (a : A) (h : k < n) (h' : k < n + 1) :
    (Fin.snoc x' a : Fin (n + 1) → A) ⟨k, h'⟩ = x' ⟨k, h⟩ := by
  simp [Fin.snoc, h]

lemma snoc_eq {A : Type*} {n : ℕ} (x' : Fin n → A) (a : A) (h' : n < n + 1) :
    (Fin.snoc x' a : Fin (n + 1) → A) ⟨n, h'⟩ = a := by
  simp [Fin.snoc]

lemma sum_bern (r : ℝ) : ∑ b : Bool, bernPmf r b = 1 := by
  simp [Fintype.sum_bool, bernPmf]

lemma sum_bern_zr (r : ℝ) : ∑ b : Bool, bernPmf r b * zr b = r := by
  simp [Fintype.sum_bool, bernPmf, zr]

lemma interKernel_rowsum (P : Platform K) (hP : P.Valid) (m : Fin (K + 1)) :
    ∑ k', P.interKernel m k' = 1 := by
  obtain ⟨_, hl, _, _, ⟨ht0, htp, _⟩⟩ := hP
  have htnn : ∀ j, 0 ≤ extv P.tau j := by
    intro j; simp only [extv]; split_ifs with h
    · by_cases h0 : (⟨j, h⟩ : Fin (K + 1)) = 0
      · rw [h0, ht0]
      · exact (htp _ h0).le
    · rfl
  have ht0' : extv P.tau 0 = 0 := by simp [extv]; exact ht0
  rw [Finset.sum_congr rfl (fun k' _ => interKernel_eq P m k')]
  rw [sum_fin_eq (fun k' => Mn P.lam (extv P.tau) m k')]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : (m : ℕ) + 1 ≤ K + 1),
    Mn_rowsum P.lam _ hl htnn ht0' m]
  rw [Finset.sum_eq_zero (fun k hk => Mn_gt P.lam _ (by simp at hk; omega))]; ring

/-- booking step as a push-forward -/
lemma bookStep_push (ν q g : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) :
    ∑ m, Platform.bookStep ν q m * g m =
      ∑ k, ν k * ∑ b : Bool, bernPmf (q k) b * g (Platform.postState k b) := by
  have hrK : extv q K = 0 := by
    have := extv_coe q (Fin.last K); simp only [Fin.val_last] at this; rw [this, hqK]
  have hL : ∑ m, Platform.bookStep ν q m * g m = ∑ m ∈ range (K + 1),
      (extv ν m * (1 - extv q m) + (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1))) * extv g m := by
    rw [← sum_fin_eq (fun m => (extv ν m * (1 - extv q m) +
      (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1))) * extv g m)]
    exact Finset.sum_congr rfl (fun m _ => by simp only [bookStep_eq, extv_coe])
  have hR : ∑ k, ν k * ∑ b : Bool, bernPmf (q k) b * g (Platform.postState k b) =
      ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)) := by
    rw [← sum_fin_eq (fun k => extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false, extv_coe]
    by_cases hk : (k : ℕ) < K
    · have : Platform.postState k true = ⟨(k : ℕ) + 1, by omega⟩ := by
        simp [Platform.postState]; omega
      rw [this, show Platform.postState k false = k by simp [Platform.postState]]
      rw [show extv g ((k : ℕ) + 1) = g ⟨(k : ℕ) + 1, by omega⟩ from extv_coe g ⟨(k : ℕ) + 1, by omega⟩]
      ring
    · have hkK : k = Fin.last K := by ext; simp; omega
      subst hkK
      rw [hqK, show Platform.postState (Fin.last K) false = Fin.last K by simp [Platform.postState]]
      ring
  rw [hL, hR]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun m => (if m = 0 then 0 else extv ν (m - 1) * extv q (m - 1)) * extv g m)]
  simp only [Nat.add_sub_cancel, if_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false]
  have e3 : ∑ k ∈ range (K + 1), extv ν k * ((1 - extv q k) * extv g k + extv q k * extv g (k + 1)) =
      ∑ k ∈ range (K + 1), extv ν k * (1 - extv q k) * extv g k +
        ∑ k ∈ range (K + 1), extv ν k * extv q k * extv g (k + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e3, Finset.sum_range_succ (fun k => extv ν k * extv q k * extv g (k + 1)), hrK]; ring

/-- the transition into the next customer's state -/
noncomputable def Tn (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (x : Fin N → Fin (K + 1))
    (y : Fin N → Bool) (a : Fin (K + 1)) : ℝ :=
  if h : 0 < N then P.interKernel (Platform.postState (x ⟨N - 1, by omega⟩) (y ⟨N - 1, by omega⟩)) a
  else ν₁ a

lemma Tn_sum (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) {N : ℕ}
    (x : Fin N → Fin (K + 1)) (y : Fin N → Bool) : ∑ a, Tn P ν₁ x y a = 1 := by
  unfold Tn
  split_ifs
  · exact interKernel_rowsum P hP _
  · exact hν.2

lemma pw_snoc (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin (N + 1) → Bool)
    (x' : Fin N → Fin (K + 1)) (y' : Fin N → Bool) (a : Fin (K + 1)) (b : Bool) :
    P.pathWeight ν₁ Z (Fin.snoc x' a) (Fin.snoc y' b) =
      P.pathWeight ν₁ (Fin.init Z) x' y' * Tn P ν₁ x' y' a *
        bernPmf (P.p (Z (Fin.last N)) a) b := by
  cases N with
  | zero =>
    simp [Platform.pathWeight, Tn, Fin.snoc]
    try ring
  | succ n =>
    unfold Platform.pathWeight Tn
    rw [Fin.prod_univ_castSucc (fun i => bernPmf (P.p (Z i) ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) i))
      ((Fin.snoc y' b : Fin (n + 2) → Bool) i))]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 2) => if h : (i : ℕ) + 1 < n + 1 + 1 then
      P.interKernel (Platform.postState ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) i)
        ((Fin.snoc y' b : Fin (n + 2) → Bool) i)) ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨i + 1, h⟩)
      else 1)]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 1) => if h : ((Fin.castSucc i : Fin (n + 2)) : ℕ) + 1 < n + 1 + 1 then
      P.interKernel (Platform.postState ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) (Fin.castSucc i))
        ((Fin.snoc y' b : Fin (n + 2) → Bool) (Fin.castSucc i)))
          ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨(Fin.castSucc i : Fin (n + 2)) + 1, h⟩)
      else 1)]
    rw [Fin.prod_univ_castSucc (fun i : Fin (n + 1) => if h : (i : ℕ) + 1 < n + 1 then
      P.interKernel (Platform.postState (x' i) (y' i)) (x' ⟨i + 1, h⟩) else 1)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Fin.init,
      lt_irrefl, dif_neg (lt_irrefl _), mul_one, dite_false]
    have h0 : (Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨0, by omega⟩ = x' ⟨0, by omega⟩ :=
      snoc_lt x' a (by omega) (by omega)
    have hlast : (Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨n + 1, by omega⟩ = a := snoc_eq x' a _
    have hmid : ∀ i : Fin n, (if h : (i : ℕ) + 1 < n + 1 + 1 then
        P.interKernel (Platform.postState (x' (Fin.castSucc i)) (y' (Fin.castSucc i)))
          ((Fin.snoc x' a : Fin (n + 2) → Fin (K + 1)) ⟨i + 1, h⟩) else 1) =
        (if h : (i : ℕ) + 1 < n + 1 then
          P.interKernel (Platform.postState (x' (Fin.castSucc i)) (y' (Fin.castSucc i))) (x' ⟨i + 1, h⟩)
          else 1) := by
      intro i
      rw [dif_pos (by omega), dif_pos (by omega), snoc_lt x' a (by omega) (by omega)]
    simp only [dif_pos (show 0 < n + 1 + 1 by omega), dif_pos (show 0 < n + 1 by omega), h0]
    rw [Finset.prod_congr rfl (fun i _ => hmid i)]
    simp only [dif_pos (show n + 1 < n + 1 + 1 by omega), hlast]
    simp only [show n + 1 - 1 = n from rfl]
    ring_nf
    rfl

lemma sum_pw_snoc (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) {N : ℕ} (Z : Fin (N + 1) → Bool)
    (G : (Fin (N + 1) → Fin (K + 1)) → (Fin (N + 1) → Bool) → ℝ) :
    ∑ x, ∑ y, P.pathWeight ν₁ Z x y * G x y =
      ∑ x' : Fin N → Fin (K + 1), ∑ y' : Fin N → Bool, P.pathWeight ν₁ (Fin.init Z) x' y' *
        ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last N)) a) b *
          G (Fin.snoc x' a) (Fin.snoc y' b) := by
  rw [sum_snoc]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_comm, sum_snoc]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [pw_snoc]; ring

lemma pw_total (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) :
    ∀ (N : ℕ) (Z : Fin N → Bool), ∑ x, ∑ y, P.pathWeight ν₁ Z x y = 1 := by
  intro N
  induction N with
  | zero => intro Z; simp [Platform.pathWeight]
  | succ n ih =>
    intro Z
    have := sum_pw_snoc P ν₁ Z (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this]
    rw [← ih (Fin.init Z)]
    refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun y' _ => ?_))
    rw [show ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last n)) a) b = 1 by
      rw [← Tn_sum P hP ν₁ hν x' y']
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum, sum_bern, mul_one]]
    ring

lemma lawSeen_congr (P : Platform K) (ν₁ : Fin (K + 1) → ℝ) (ζ ζ' : ℕ → Bool) :
    ∀ i, (∀ j, j < i → ζ j = ζ' j) → P.lawSeen ν₁ ζ i = P.lawSeen ν₁ ζ' i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    simp only [Platform.lawSeen]
    rw [ih (fun j hj => h j (by omega)), h i (by omega)]

lemma extendAssign_init {N : ℕ} (Z : Fin (N + 1) → Bool) (j : ℕ) (hj : j < N) :
    extendAssign Z j = extendAssign (Fin.init Z) j := by
  simp [extendAssign, hj, Nat.lt_succ_of_lt hj, Fin.init]

lemma pw_next (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) :
    ∀ (N : ℕ) (Z : Fin N → Bool) (h : Fin (K + 1) → ℝ),
      ∑ x, ∑ y, P.pathWeight ν₁ Z x y * ∑ a, Tn P ν₁ x y a * h a =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) N k * h k := by
  intro N
  induction N with
  | zero => intro Z h; simp [Platform.pathWeight, Tn, Platform.lawSeen]
  | succ n ih =>
    intro Z h
    have e := sum_pw_snoc P ν₁ Z (fun x y => ∑ a, Tn P ν₁ x y a * h a)
    rw [e]
    have hT : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool) (a' : Fin (K + 1)) (b : Bool),
        ∑ a, Tn P ν₁ (Fin.snoc x' a' : Fin (n + 1) → Fin (K + 1)) (Fin.snoc y' b) a * h a =
          ∑ a, P.interKernel (Platform.postState a' b) a * h a := by
      intro x' y' a' b
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Tn, dif_pos (Nat.succ_pos n), show n + 1 - 1 = n from rfl,
        snoc_eq x' a', snoc_eq y' b]
    simp only [hT]
    set h' : Fin (K + 1) → ℝ := fun a' => ∑ b : Bool, bernPmf (P.p (Z (Fin.last n)) a') b *
      ∑ a, P.interKernel (Platform.postState a' b) a * h a with hh'
    have e2 : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool),
        ∑ a', ∑ b : Bool, Tn P ν₁ x' y' a' * bernPmf (P.p (Z (Fin.last n)) a') b *
          ∑ a, P.interKernel (Platform.postState a' b) a * h a = ∑ a', Tn P ν₁ x' y' a' * h' a' := by
      intro x' y'
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      simp only [hh', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    simp only [e2]
    rw [ih (Fin.init Z) h']
    -- right side
    simp only [Platform.lawSeen, Platform.stepLaw]
    have hz : extendAssign Z n = Z (Fin.last n) := by simp [extendAssign, Fin.last]
    rw [lawSeen_congr P ν₁ (extendAssign Z) (extendAssign (Fin.init Z)) n
      (fun j hj => extendAssign_init Z j hj), hz]
    have hpK : P.p (Z (Fin.last n)) (Fin.last K) = 0 := by
      obtain ⟨_, _, ⟨_, h0, _⟩, ⟨_, h1, _⟩, _⟩ := hP
      unfold Platform.p; split_ifs <;> assumption
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [bookStep_push _ _ (fun m => ∑ a, P.interKernel m a * h a) hpK]

lemma pw_marginal (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ) (hν : IsProbVec ν₁) :
    ∀ (N : ℕ) (Z : Fin N → Bool) (i : ℕ) (hi : i < N),
      ∑ x, ∑ y, P.pathWeight ν₁ Z x y * zr (y ⟨i, hi⟩) =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) i k * P.p (Z ⟨i, hi⟩) k := by
  intro N
  induction N with
  | zero => intro Z i hi; omega
  | succ n ih =>
    intro Z i hi
    rw [sum_pw_snoc P ν₁ Z (fun x y => zr (y ⟨i, hi⟩))]
    rcases Nat.lt_or_ge i n with hin | hin
    · have hT : ∀ (x' : Fin n → Fin (K + 1)) (y' : Fin n → Bool),
          ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last n)) a) b *
            zr ((Fin.snoc y' b : Fin (n + 1) → Bool) ⟨i, hi⟩) = zr (y' ⟨i, hin⟩) := by
        intro x' y'
        simp only [snoc_lt y' _ hin hi]
        calc _ = ∑ a, Tn P ν₁ x' y' a * zr (y' ⟨i, hin⟩) :=
              Finset.sum_congr rfl (fun a _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_bern, mul_one])
          _ = zr (y' ⟨i, hin⟩) := by rw [← Finset.sum_mul, Tn_sum P hP ν₁ hν, one_mul]
      simp only [hT]
      rw [ih (Fin.init Z) i hin]
      rw [lawSeen_congr P ν₁ (extendAssign (Fin.init Z)) (extendAssign Z) i
        (fun j hj => (extendAssign_init Z j (by omega)).symm)]
      rfl
    · have hin' : i = n := by omega
      subst hin'
      have hT : ∀ (x' : Fin i → Fin (K + 1)) (y' : Fin i → Bool),
          ∑ a, ∑ b : Bool, Tn P ν₁ x' y' a * bernPmf (P.p (Z (Fin.last i)) a) b *
            zr ((Fin.snoc y' b : Fin (i + 1) → Bool) ⟨i, hi⟩) =
            ∑ a, Tn P ν₁ x' y' a * P.p (Z (Fin.last i)) a := by
        intro x' y'
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [snoc_eq y']
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, sum_bern_zr]
      simp only [hT]
      rw [pw_next P hP ν₁ i (Fin.init Z)]
      rw [lawSeen_congr P ν₁ (extendAssign (Fin.init Z)) (extendAssign Z) i
        (fun j hj => (extendAssign_init Z j hj).symm)]
      rfl

end BSp

open InterferenceDecision BSp in
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ)
    (hν : IsProbVec ν₁) {N : ℕ} (Z : Fin N → Bool) :
    ∑ x, ∑ y, P.pathWeight ν₁ Z x y = 1 ∧
      ∀ i : Fin N, ∑ x, ∑ y, P.pathWeight ν₁ Z x y * zr (y i) =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) i k * P.p (Z i) k :=
  ⟨pw_total P hP ν₁ hν N Z, fun i => pw_marginal P hP ν₁ hν N Z i i.isLt⟩
