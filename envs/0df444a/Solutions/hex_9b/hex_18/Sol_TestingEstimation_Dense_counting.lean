-- Prove2me | solution 1 for TestingEstimation.Dense.counting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:19.488343+00:00
-- url     : https://prove2.me/submissions/17273144-aca7-40ed-b152-23037127eb6d

import Theorems.hex_7f.hex_e4.Thm_TestingEstimation_Dense_weighted_rejection
import Theorems.hex_b9.hex_9e.Thm_TestingEstimation_Dense_affine_edit_cost
import Definitions.hex_a6.hex_1f.Def_TestingEstimation_Dense_Labels

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem card_edge (m : ℕ) : Fintype.card (Edge m) = m.choose 2 := by
  rw [Fintype.card_subtype, Nat.choose_two_right]
  have h : (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = ∑ q : Fin m, (q : ℕ) := by
    rw [card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product_right]
    refine sum_congr rfl (fun q _ => ?_)
    rw [← sum_filter, ← card_eq_sum_ones]
    rw [show (univ.filter (fun p : Fin m => p < q)) = Finset.Iio q by ext; simp]
    simp
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i) m]
  have := Finset.sum_range_id_mul_two m
  omega

abbrev Slot (a : ℕ) := Option (Fin a ⊕ Fin a ⊕ Edge a)

def spInv {a : ℕ} : Slot a → Edge (a+2)
  | none => ⟨((0 : Fin (a+2)), (1 : Fin (a+2))), by rw [Fin.lt_def]; simp⟩
  | some (.inl c) => ⟨(0, ⟨c.val+2, by omega⟩), by rw [Fin.lt_def]; simp⟩
  | some (.inr (.inl c)) => ⟨(1, ⟨c.val+2, by omega⟩), by rw [Fin.lt_def]; simp⟩
  | some (.inr (.inr e)) => ⟨(⟨e.val.1.val+2, by omega⟩, ⟨e.val.2.val+2, by omega⟩), by
      have : e.val.1.val < e.val.2.val := e.property; rw [Fin.lt_def]; simp; omega⟩

def spFun {a : ℕ} (e : Edge (a+2)) : Slot a :=
  if h0 : e.val.1.val = 0 then
    (if h1 : e.val.2.val = 1 then none else some (.inl ⟨e.val.2.val - 2, by
      have : e.val.1.val < e.val.2.val := e.property; have := e.val.2.isLt; omega⟩))
  else if h1 : e.val.1.val = 1 then some (.inr (.inl ⟨e.val.2.val - 2, by
      have : e.val.1.val < e.val.2.val := e.property; have := e.val.2.isLt; omega⟩))
  else some (.inr (.inr ⟨(⟨e.val.1.val - 2, by
      have : e.val.1.val < e.val.2.val := e.property; have := e.val.2.isLt; omega⟩,
      ⟨e.val.2.val - 2, by
      have : e.val.1.val < e.val.2.val := e.property; have := e.val.2.isLt; omega⟩), by
      have : e.val.1.val < e.val.2.val := e.property; rw [Fin.lt_def]; simp; omega⟩))

theorem spFun_spInv {a : ℕ} (k : Slot a) : spFun (spInv k) = k := by
  rcases k with _ | c | c | e
  · simp [spFun, spInv]
  · simp [spFun, spInv]
  · simp [spFun, spInv]
  · have : e.val.1.val < e.val.2.val := e.property
    have h0 : ¬ (spInv (some (.inr (.inr e)))).val.1.val = 0 := by simp [spInv]
    have h1 : ¬ (spInv (some (.inr (.inr e)))).val.1.val = 1 := by simp [spInv]
    unfold spFun
    rw [dif_neg h0, dif_neg h1]
    rfl

theorem spInv_spFun {a : ℕ} (e : Edge (a+2)) : spInv (spFun e) = e := by
  obtain ⟨⟨p, q⟩, hpq⟩ := e
  have hl : p.val < q.val := hpq
  have hq := q.isLt
  unfold spFun
  by_cases h0 : p.val = 0
  · rw [dif_pos h0]
    by_cases h1 : q.val = 1
    · rw [dif_pos h1]; apply Subtype.ext; simp [spInv]; constructor <;> ext <;> simp <;> omega
    · rw [dif_neg h1]; apply Subtype.ext; simp [spInv]; constructor <;> ext <;> simp <;> omega
  · rw [dif_neg h0]
    by_cases h1 : p.val = 1
    · rw [dif_pos h1]; apply Subtype.ext; simp [spInv]; constructor <;> ext <;> simp <;> omega
    · rw [dif_neg h1]; apply Subtype.ext; simp [spInv]; constructor <;> ext <;> simp <;> omega

def sp (a : ℕ) : Edge (a+2) ≃ Slot a where
  toFun := spFun
  invFun := spInv
  left_inv := spInv_spFun
  right_inv := spFun_spInv

theorem gadget_spInv {a : ℕ} (t : Bool) (b : Graph a) (x y : Fin a → Bool) (k : Slot a) :
    gadget t b x y (spInv k) =
      match k with
      | none => t
      | some (.inl c) => x c
      | some (.inr (.inl c)) => y c
      | some (.inr (.inr e)) => b e := by
  rcases k with _ | c | c | e
  · simp [gadget, spInv]
  · simp [gadget, spInv, anchorIndex]
  · simp [gadget, spInv, anchorIndex]
  · have : e.val.1.val < e.val.2.val := e.property
    have h0 : ¬ (spInv (some (.inr (.inr e)))).val.1.val = 0 := by simp [spInv]
    have h1 : ¬ (spInv (some (.inr (.inr e)))).val.1.val = 1 := by simp [spInv]
    unfold gadget
    simp only []
    rw [dif_neg h0, dif_neg h1]
    rfl

def e01 (a : ℕ) : Edge (a+2) := spInv none

def wv {m : ℕ} (Y : WGraph m) (b : Bool) (e : Edge m) : ℝ :=
  if b then (Y e : ℝ) else 1 - (Y e : ℝ)

def pT {a : ℕ} (Y : WGraph (a+2)) (t : Bool) : ℝ := wv Y t (e01 a)
def pX {a : ℕ} (Y : WGraph (a+2)) (x : Fin a → Bool) : ℝ :=
  ∏ c, wv Y (x c) (spInv (some (.inl c)))
def pY {a : ℕ} (Y : WGraph (a+2)) (y : Fin a → Bool) : ℝ :=
  ∏ c, wv Y (y c) (spInv (some (.inr (.inl c))))
def pB {a : ℕ} (Y : WGraph (a+2)) (b : Graph a) : ℝ :=
  ∏ e, wv Y (b e) (spInv (some (.inr (.inr e))))

theorem mass_gadget {a : ℕ} (Y : WGraph (a+2)) (t : Bool) (b : Graph a) (x y : Fin a → Bool) :
    roundingMass Y (gadget t b x y) = pT Y t * pX Y x * pY Y y * pB Y b := by
  unfold roundingMass
  rw [← (sp a).symm.prod_comp]
  rw [Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [sp, Equiv.coe_fn_symm_mk, gadget_spInv]
  unfold pT pX pY pB wv e01
  ring

def gsplit (a : ℕ) : Graph (a+2) ≃ Bool × (Fin a → Bool) × (Fin a → Bool) × Graph a where
  toFun J := (J (spInv none), fun c => J (spInv (some (.inl c))),
    fun c => J (spInv (some (.inr (.inl c)))), fun e => J (spInv (some (.inr (.inr e)))))
  invFun q := gadget q.1 q.2.2.2 q.2.1 q.2.2.1
  left_inv J := by
    funext e
    rw [← spInv_spFun e]
    show gadget _ _ _ _ (spInv (spFun e)) = _
    rw [gadget_spInv]
    rcases spFun e with _ | c | c | e' <;> rfl
  right_inv q := by
    obtain ⟨t, x, y, b⟩ := q
    simp only [gadget_spInv]

theorem phi_expand {a : ℕ} (f : Rule (a+2)) (Y : WGraph (a+2)) :
    phi f Y = ∑ t : Bool, ∑ x : Fin a → Bool, ∑ y : Fin a → Bool, ∑ b : Graph a,
      pT Y t * pX Y x * pY Y y * pB Y b * ruleValue f (gadget t b x y) := by
  unfold phi roundingExpectation
  rw [← (gsplit a).symm.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun t => Fintype.sum_prod_type _)]
  refine Fintype.sum_congr _ _ (fun t => Fintype.sum_congr _ _ (fun x => ?_))
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun y => Fintype.sum_congr _ _ (fun b => ?_))
  simp only [gsplit, Equiv.coe_fn_symm_mk, mass_gadget]

def upd {m : ℕ} (Y : WGraph m) (e : Edge m) (t : Bool) : WGraph m :=
  Function.update Y e (if t then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩)

theorem spInv_ne_e01 {a : ℕ} (k : Fin a ⊕ Fin a ⊕ Edge a) : spInv (some k) ≠ e01 a := by
  intro h
  have := congrArg spFun h
  rw [e01, spFun_spInv, spFun_spInv] at this
  exact Option.some_ne_none _ this

theorem phi_delta {a : ℕ} (f : Rule (a+2)) (Y : WGraph (a+2)) :
    phi f (upd Y (e01 a) true) - phi f (upd Y (e01 a) false) =
      ∑ x : Fin a → Bool, ∑ y : Fin a → Bool, ∑ b : Graph a,
        pX Y x * pY Y y * pB Y b * derivative f b x y := by
  have hX : ∀ t x, pX (upd Y (e01 a) t) x = pX Y x := by
    intro t x; unfold pX wv upd
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Function.update_of_ne (spInv_ne_e01 _)]
  have hY : ∀ t y, pY (upd Y (e01 a) t) y = pY Y y := by
    intro t y; unfold pY wv upd
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Function.update_of_ne (spInv_ne_e01 _)]
  have hB : ∀ t b, pB (upd Y (e01 a) t) b = pB Y b := by
    intro t b; unfold pB wv upd
    refine Finset.prod_congr rfl (fun c _ => ?_)
    rw [Function.update_of_ne (spInv_ne_e01 _)]
  have hT : ∀ t t', pT (upd Y (e01 a) t) t' = if t' = t then 1 else 0 := by
    intro t t'; unfold pT wv upd
    rw [Function.update_self]
    cases t <;> cases t' <;> simp
  rw [phi_expand, phi_expand]
  simp only [hX, hY, hB, hT, Fintype.sum_bool]
  simp only [one_mul, zero_mul, zero_add, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold derivative; ring

end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem marginal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (q : ι → κ → ℝ)
    (hq : ∀ i, ∑ k, q i k = 1) {p p' : ι} (hpp : p ≠ p') (g : κ → κ → ℝ) :
    ∑ χ : ι → κ, (∏ i, q i (χ i)) * g (χ p) (χ p') =
      ∑ k, ∑ k', q p k * q p' k' * g k k' := by
  have key : ∀ k k', ∑ χ : ι → κ, (∏ i, q i (χ i)) *
      ((if χ p = k then 1 else 0) * (if χ p' = k' then 1 else 0)) = q p k * q p' k' := by
    intro k k'
    let F : ι → κ → ℝ := fun i c => q i c * (if i = p then (if c = k then 1 else 0) else 1) *
      (if i = p' then (if c = k' then 1 else 0) else 1)
    have h1 : ∀ χ : ι → κ, (∏ i, q i (χ i)) *
        ((if χ p = k then 1 else 0) * (if χ p' = k' then 1 else 0)) = ∏ i, F i (χ i) := by
      intro χ
      simp only [F, Finset.prod_mul_distrib]
      rw [Finset.prod_ite_eq' univ p (fun i => if χ i = k then (1:ℝ) else 0),
        Finset.prod_ite_eq' univ p' (fun i => if χ i = k' then (1:ℝ) else 0)]
      simp
    simp_rw [h1]
    rw [← Fintype.prod_sum]
    rw [Finset.prod_eq_mul p p' hpp]
    · simp [F, hpp, Ne.symm hpp]
    · intro c _ hc
      simp only [F, if_neg hc.1, if_neg hc.2, mul_one]
      exact hq c
    · simp
    · simp
  have h2 : ∀ χ : ι → κ, (∏ i, q i (χ i)) * g (χ p) (χ p') =
      ∑ k, ∑ k', g k k' * ((∏ i, q i (χ i)) *
        ((if χ p = k then 1 else 0) * (if χ p' = k' then 1 else 0))) := by
    intro χ
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (χ p)]
    · rw [Finset.sum_eq_single (χ p')]
      · simp; ring
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k' _ => ?_)
  rw [← Finset.mul_sum, key]; ring

theorem pairs_to_edges {n : ℕ} (h : Fin n → Fin n → ℝ) :
    ∑ p, ∑ q, h p q = ∑ e : Edge n, (h e.val.1 e.val.2 + h e.val.2 e.val.1) + ∑ p, h p p := by
  rw [← Fintype.sum_prod_type' (f := h)]
  have hsplit : ∀ x : Fin n × Fin n, h x.1 x.2 =
      (if x.1 < x.2 then h x.1 x.2 else 0) + (if x.2 < x.1 then h x.1 x.2 else 0) +
      (if x.1 = x.2 then h x.1 x.2 else 0) := by
    intro x
    rcases lt_trichotomy x.1 x.2 with hl | he | hg
    · simp [hl, hl.ne, not_lt.2 hl.le]
    · simp [he]
    · simp [hg, hg.ne', not_lt.2 hg.le]
  rw [Fintype.sum_congr _ _ hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ x : Fin n × Fin n, (if x.1 < x.2 then h x.1 x.2 else 0) =
      ∑ e : Edge n, h e.val.1 e.val.2 := by
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    apply Finset.sum_bij (fun x _ => x)
    · intro x _; exact Finset.mem_univ _
    · intro x _ y _ hxy; exact hxy
    · intro e _; exact ⟨⟨e.val, by simpa using e.property⟩, by simp, rfl⟩
    · intro x _; rfl
  have hB : ∑ x : Fin n × Fin n, (if x.2 < x.1 then h x.1 x.2 else 0) =
      ∑ e : Edge n, h e.val.2 e.val.1 := by
    have e1 : ∑ x : Fin n × Fin n, (if x.2 < x.1 then h x.1 x.2 else 0) =
        ∑ x : Fin n × Fin n, (if x.1 < x.2 then h x.2 x.1 else 0) := by
      refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun x => ?_)
      rfl
    rw [e1, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
    apply Finset.sum_bij (fun x _ => x)
    · intro x _; exact Finset.mem_univ _
    · intro x _ y _ hxy; exact hxy
    · intro e _; exact ⟨⟨e.val, by simpa using e.property⟩, by simp, rfl⟩
    · intro x _; rfl
  have hC : ∑ x : Fin n × Fin n, (if x.1 = x.2 then h x.1 x.2 else 0) = ∑ p, h p p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_ite_eq]; simp
  rw [hA, hB, hC, Finset.sum_add_distrib]

theorem sum_prod_bool {a : ℕ} (F : Fin a → Bool → ℝ) :
    ∑ x : Fin a → Bool, ∏ c, F c (x c) = ∏ c, (F c true + F c false) := by
  rw [← Fintype.prod_sum]
  simp

end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

def anc {a : ℕ} (i : Fin a) : Fin (a+2) := ⟨i.val + 2, by omega⟩

def anchors {a n : ℕ} (v : Fin (a+2) ↪ Fin n) : Fin a ↪ Fin n :=
  ⟨fun i => v (anc i), fun i j h => by
    have := v.injective h
    simp only [anc, Fin.ext_iff] at this
    exact Fin.ext (by omega)⟩

def Adm {a n : ℕ} (w : Fin a ↪ Fin n) (pq : Fin n × Fin n) : Prop :=
  pq.1 ≠ pq.2 ∧ pq.1 ∉ Set.range w ∧ pq.2 ∉ Set.range w

def mkFun {a n : ℕ} (w : Fin a ↪ Fin n) (p q : Fin n) (j : Fin (a+2)) : Fin n :=
  if h0 : j.val = 0 then p else if h1 : j.val = 1 then q else w ⟨j.val - 2, by omega⟩

theorem fin_cases3 {a : ℕ} (j : Fin (a+2)) : j = 0 ∨ j = 1 ∨ ∃ i : Fin a, j = anc i := by
  by_cases h0 : j.val = 0
  · left; exact Fin.ext h0
  · by_cases h1 : j.val = 1
    · right; left; exact Fin.ext h1
    · right; right; exact ⟨⟨j.val - 2, by omega⟩, Fin.ext (by simp only [anc]; omega)⟩

theorem mkFun_0 {a n : ℕ} (w : Fin a ↪ Fin n) (p q : Fin n) : mkFun w p q 0 = p := by
  simp [mkFun]
theorem mkFun_1 {a n : ℕ} (w : Fin a ↪ Fin n) (p q : Fin n) : mkFun w p q 1 = q := by
  simp [mkFun]
theorem mkFun_anc {a n : ℕ} (w : Fin a ↪ Fin n) (p q : Fin n) (i : Fin a) :
    mkFun w p q (anc i) = w i := by
  simp [mkFun, anc]

theorem anc_ne_0 {a : ℕ} (i : Fin a) : anc i ≠ 0 := by
  intro h; simp [anc, Fin.ext_iff] at h
theorem anc_ne_1 {a : ℕ} (i : Fin a) : anc i ≠ 1 := by
  intro h; simp [anc, Fin.ext_iff] at h; (try omega)

def mkEmb {a n : ℕ} (w : Fin a ↪ Fin n) (pq : Fin n × Fin n) (h : Adm w pq) :
    Fin (a+2) ↪ Fin n :=
  ⟨mkFun w pq.1 pq.2, by
    obtain ⟨h1, h2, h3⟩ := h
    intro i j hij
    rcases fin_cases3 i with rfl | rfl | ⟨i', rfl⟩ <;>
      rcases fin_cases3 j with rfl | rfl | ⟨j', rfl⟩ <;>
      simp only [mkFun_0, mkFun_1, mkFun_anc] at hij
    · rfl
    · exact absurd hij h1
    · exact absurd ⟨j', hij.symm⟩ h2
    · exact absurd hij.symm h1
    · rfl
    · exact absurd ⟨j', hij.symm⟩ h3
    · exact absurd ⟨i', hij⟩ h2
    · exact absurd ⟨i', hij⟩ h3
    · rw [w.injective hij]⟩

theorem v_adm {a n : ℕ} (v : Fin (a+2) ↪ Fin n) : Adm (anchors v) (v 0, v 1) := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := v.injective h; simp [Fin.ext_iff] at this
  · rintro ⟨i, hi⟩
    have := v.injective hi; simp [anchors, anc, Fin.ext_iff] at this
  · rintro ⟨i, hi⟩
    have := v.injective hi; simp [anc, Fin.ext_iff] at this

def embSigma (a n : ℕ) :
    (Fin (a+2) ↪ Fin n) ≃ (Σ w : Fin a ↪ Fin n, {pq : Fin n × Fin n // Adm w pq}) where
  toFun v := ⟨anchors v, ⟨(v 0, v 1), v_adm v⟩⟩
  invFun x := mkEmb x.1 x.2.1 x.2.2
  left_inv v := by
    apply Function.Embedding.ext; intro j
    simp only [mkEmb, Function.Embedding.coeFn_mk]
    rcases fin_cases3 j with rfl | rfl | ⟨i, rfl⟩
    · exact mkFun_0 _ _ _
    · exact mkFun_1 _ _ _
    · rw [mkFun_anc]; rfl
  right_inv x := by
    obtain ⟨w, ⟨⟨p, q⟩, h⟩⟩ := x
    apply Sigma.subtype_ext
    · ext i; simp only [anchors, mkEmb, Function.Embedding.coeFn_mk, mkFun_anc]
    · simp only [mkEmb, Function.Embedding.coeFn_mk, mkFun_0, mkFun_1]

theorem emb_decomp {a n : ℕ} (Φ : (Fin a ↪ Fin n) → Fin n → Fin n → ℝ) :
    ∑ v : Fin (a+2) ↪ Fin n, Φ (anchors v) (v 0) (v 1) =
      ∑ w : Fin a ↪ Fin n, ∑ p, ∑ q, (if Adm w (p,q) then Φ w p q else 0) := by
  rw [← (embSigma a n).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Fintype.sum_prod_type' (f := fun (p q : Fin n) => if Adm w (p,q) then Φ w p q else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_bij (fun x _ => x)
  · intro x _; simp
  · intro x _ y _ hxy; exact hxy
  · intro x _; exact ⟨x, Finset.mem_univ _, rfl⟩
  · intro x _
    simp only [embSigma, Equiv.coe_fn_symm_mk, mkEmb, Function.Embedding.coeFn_mk]
    congr 1 <;> first
      | (apply Function.Embedding.ext; intro i; simp only [anchors, Function.Embedding.coeFn_mk]; exact mkFun_anc _ _ _ _)
      | exact mkFun_0 _ _ _
      | exact mkFun_1 _ _ _

end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem sum_prod_bool_fin {a : ℕ} (F : Fin a → Bool → ℝ) :
    ∑ x : Fin a → Bool, ∏ c, F c (x c) = ∏ c, (F c true + F c false) := by
  rw [← Fintype.prod_sum]
  simp

theorem sum_prod_bool_edge {a : ℕ} (F : Edge a → Bool → ℝ) :
    ∑ x : Edge a → Bool, ∏ c, F c (x c) = ∏ c, (F c true + F c false) := by
  rw [← Fintype.prod_sum]
  simp

def mw {n : ℕ} (g : WGraph n) (t : Bool) (u u' : Fin n) : ℝ :=
  if h : u ≠ u' then wv g t (mkEdge u u' h) else (if t then 1 else 0)

theorem mw_nonneg {n : ℕ} (g : WGraph n) (t : Bool) (u u' : Fin n) : 0 ≤ mw g t u u' := by
  unfold mw
  by_cases h : u ≠ u'
  · rw [dif_pos h]; unfold wv
    have := (g (mkEdge u u' h)).property
    simp only [Set.mem_Icc] at this
    cases t <;> simp <;> linarith
  · rw [dif_neg h]; cases t <;> simp

theorem mw_sum {n : ℕ} (g : WGraph n) (u u' : Fin n) : mw g true u u' + mw g false u u' = 1 := by
  unfold mw
  by_cases h : u ≠ u'
  · rw [dif_pos h, dif_pos h]; unfold wv; simp
  · rw [dif_neg h, dif_neg h]; simp

theorem mw_of_ne {n : ℕ} (g : WGraph n) (t : Bool) (u u' : Fin n) (h : u ≠ u') :
    mw g t u u' = wv g t (mkEdge u u' h) := by
  unfold mw; rw [dif_pos h]

section core
variable {a n : ℕ} (f : Rule (a+2)) (M : Edge (a+2) → WGraph n)

def QX (w : Fin a ↪ Fin n) (u : Fin n) (x : Fin a → Bool) : ℝ :=
  ∏ c, mw (M (spInv (some (.inl c)))) (x c) u (w c)
def QY (w : Fin a ↪ Fin n) (u : Fin n) (y : Fin a → Bool) : ℝ :=
  ∏ c, mw (M (spInv (some (.inr (.inl c))))) (y c) u (w c)
def QB (w : Fin a ↪ Fin n) (b : Graph a) : ℝ :=
  ∏ e : Edge a, mw (M (spInv (some (.inr (.inr e))))) (b e) (w e.val.1) (w e.val.2)
def Kp (w : Fin a ↪ Fin n) (b : Graph a) (p q : Fin n) : ℝ :=
  ∑ x : Fin a → Bool, ∑ y : Fin a → Bool, QX M w p x * QY M w q y * derivative f b x y
def Df (w : Fin a ↪ Fin n) (p q : Fin n) : ℝ := ∑ b : Graph a, QB M w b * Kp f M w b p q
def Yof (v : Fin (a+2) ↪ Fin n) : WGraph (a+2) := fun e => M e (mapEdge v e)

theorem QX_nonneg (w : Fin a ↪ Fin n) (u : Fin n) (x : Fin a → Bool) : 0 ≤ QX M w u x :=
  Finset.prod_nonneg (fun _ _ => mw_nonneg _ _ _ _)
theorem QY_nonneg (w : Fin a ↪ Fin n) (u : Fin n) (y : Fin a → Bool) : 0 ≤ QY M w u y :=
  Finset.prod_nonneg (fun _ _ => mw_nonneg _ _ _ _)
theorem QB_nonneg (w : Fin a ↪ Fin n) (b : Graph a) : 0 ≤ QB M w b :=
  Finset.prod_nonneg (fun _ _ => mw_nonneg _ _ _ _)
theorem QX_sum (w : Fin a ↪ Fin n) (u : Fin n) : ∑ x, QX M w u x = 1 := by
  unfold QX; rw [sum_prod_bool_fin (fun c t => mw (M (spInv (some (.inl c)))) t u (w c))]; simp [mw_sum]
theorem QY_sum (w : Fin a ↪ Fin n) (u : Fin n) : ∑ y, QY M w u y = 1 := by
  unfold QY; rw [sum_prod_bool_fin (fun c t => mw (M (spInv (some (.inr (.inl c))))) t u (w c))]; simp [mw_sum]
theorem QB_sum (w : Fin a ↪ Fin n) : ∑ b, QB M w b = 1 := by
  unfold QB; rw [sum_prod_bool_edge (fun e t => mw (M (spInv (some (.inr (.inr e))))) t (w e.val.1) (w e.val.2))]; simp [mw_sum]

theorem delta_eq (v : Fin (a+2) ↪ Fin n) :
    phi f (upd (Yof M v) (e01 a) true) - phi f (upd (Yof M v) (e01 a) false) =
      Df f M (anchors v) (v 0) (v 1) := by
  rw [phi_delta]
  have hX : ∀ x, pX (Yof M v) x = QX M (anchors v) (v 0) x := by
    intro x; unfold pX QX
    refine Finset.prod_congr rfl (fun c _ => ?_)
    have hne : v 0 ≠ (anchors v) c := fun h => by
      have := v.injective h; simp [anchors, anc, Fin.ext_iff] at this
    rw [mw_of_ne _ _ _ _ hne]; rfl
  have hY : ∀ y, pY (Yof M v) y = QY M (anchors v) (v 1) y := by
    intro y; unfold pY QY
    refine Finset.prod_congr rfl (fun c _ => ?_)
    have hne : v 1 ≠ (anchors v) c := fun h => by
      have := v.injective h; simp [anchors, anc, Fin.ext_iff] at this
    rw [mw_of_ne _ _ _ _ hne]; rfl
  have hB : ∀ b, pB (Yof M v) b = QB M (anchors v) b := by
    intro b; unfold pB QB
    refine Finset.prod_congr rfl (fun e _ => ?_)
    have hne : (anchors v) e.val.1 ≠ (anchors v) e.val.2 := fun h =>
      (ne_of_lt e.property) ((anchors v).injective h)
    rw [mw_of_ne _ _ _ _ hne]; rfl
  simp only [hX, hY, hB]
  unfold Df Kp
  simp_rw [Finset.mul_sum]
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun b _ => by ring))

end core
end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem fourA {α β : Type*} [Fintype α] [Fintype β] (A C : α → ℝ) (B D : β → ℝ)
    (h : α → β → ℝ) (hB : ∑ y, B y = 1) (hC : ∑ x, C x = 1) :
    ∑ xy : α × β, ∑ xy' : α × β, (A xy.1 * B xy.2) * (C xy'.1 * D xy'.2) * h xy.1 xy'.2 =
      ∑ x, ∑ y', A x * D y' * h x y' := by
  simp only [Fintype.sum_prod_type]
  have e : ∀ x y x' y', A x * B y * (C x' * D y') * h x y' = B y * (C x' * (A x * D y' * h x y')) := by
    intros; ring
  simp only [e, ← Finset.mul_sum]
  simp only [← Finset.sum_mul, hB, hC, one_mul]

theorem fourB {α β : Type*} [Fintype α] [Fintype β] (A C : α → ℝ) (B D : β → ℝ)
    (h : α → β → ℝ) (hA : ∑ x, A x = 1) (hD : ∑ y, D y = 1) :
    ∑ xy : α × β, ∑ xy' : α × β, (A xy.1 * B xy.2) * (C xy'.1 * D xy'.2) * h xy'.1 xy.2 =
      ∑ x', ∑ y, C x' * B y * h x' y := by
  simp only [Fintype.sum_prod_type]
  have e : ∀ x y x' y', A x * B y * (C x' * D y') * h x' y = A x * (D y' * (C x' * B y * h x' y)) := by
    intros; ring
  simp only [e, ← Finset.mul_sum]
  simp only [← Finset.sum_mul, hA, hD, one_mul]
  rw [Finset.sum_comm]

theorem kernel_none_left {a : ℕ} (f : Rule (a+2)) (b : Graph a) (ω : Color a) :
    kernel f b none ω = 0 := by cases ω <;> rfl
theorem kernel_none_right {a : ℕ} (f : Rule (a+2)) (b : Graph a) (ω : Color a) :
    kernel f b ω none = 0 := by
  rcases ω with _ | ⟨x, y⟩ <;> rfl

section core2
variable {a n : ℕ} (f : Rule (a+2)) (M : Edge (a+2) → WGraph n)

def qc (w : Fin a ↪ Fin n) (u : Fin n) (ω : Color a) : ℝ :=
  if u ∈ Set.range w then (if ω = none then 1 else 0)
  else (match ω with | none => 0 | some xy => QX M w u xy.1 * QY M w u xy.2)

theorem qc_sum (w : Fin a ↪ Fin n) (u : Fin n) : ∑ ω, qc M w u ω = 1 := by
  rw [Fintype.sum_option]
  unfold qc
  by_cases h : u ∈ Set.range w
  · simp [h]
  · simp only [h, if_false]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, QY_sum, mul_one, QX_sum, zero_add]

theorem qc_nonneg (w : Fin a ↪ Fin n) (u : Fin n) (ω : Color a) : 0 ≤ qc M w u ω := by
  unfold qc
  split_ifs
  · norm_num
  · norm_num
  · rcases ω with _ | ⟨x, y⟩
    · exact le_refl _
    · exact mul_nonneg (QX_nonneg _ _ _ _) (QY_nonneg _ _ _ _)

def Avoid (w : Fin a ↪ Fin n) (e : Edge n) : Prop :=
  e.val.1 ∉ Set.range w ∧ e.val.2 ∉ Set.range w

theorem test_side (w : Fin a ↪ Fin n) (b : Graph a) (R : PairFunction n) :
    ∑ χ : Fin n → Color a, (∏ u, qc M w u (χ u)) *
        ∑ e : Edge n, R e * kernel f b (χ e.val.1) (χ e.val.2) =
      ∑ e : Edge n, R e * (if Avoid w e then
        (Kp f M w b e.val.1 e.val.2 + Kp f M w b e.val.2 e.val.1) / 2 else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have h1 : ∀ χ : Fin n → Color a, (∏ u, qc M w u (χ u)) * (R e * kernel f b (χ e.val.1) (χ e.val.2))
      = R e * ((∏ u, qc M w u (χ u)) * kernel f b (χ e.val.1) (χ e.val.2)) := fun χ => by ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  rw [marginal (fun u ω => qc M w u ω) (qc_sum M w) (ne_of_lt e.property) (kernel f b)]
  by_cases ha : e.val.1 ∈ Set.range w
  · have hav : ¬ Avoid w e := fun h => h.1 ha
    rw [if_neg hav]
    have : ∀ ω, qc M w e.val.1 ω = if ω = none then 1 else 0 := fun ω => by
      unfold qc; rw [if_pos ha]
    apply Finset.sum_eq_zero; intro ω _; apply Finset.sum_eq_zero; intro ω' _
    rw [this]
    split_ifs with h
    · subst h; rw [kernel_none_left]; ring
    · ring
  by_cases hb : e.val.2 ∈ Set.range w
  · have hav : ¬ Avoid w e := fun h => h.2 hb
    rw [if_neg hav]
    have : ∀ ω, qc M w e.val.2 ω = if ω = none then 1 else 0 := fun ω => by
      unfold qc; rw [if_pos hb]
    simp only [this, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, kernel_none_right, Finset.sum_const_zero]
  · have hav : Avoid w e := ⟨ha, hb⟩
    rw [if_pos hav]
    have hq1 : ∀ ω, qc M w e.val.1 ω = (match ω with | none => 0 | some xy => QX M w e.val.1 xy.1 * QY M w e.val.1 xy.2) := fun ω => by
      unfold qc; rw [if_neg ha]
    have hq2 : ∀ ω, qc M w e.val.2 ω = (match ω with | none => 0 | some xy => QX M w e.val.2 xy.1 * QY M w e.val.2 xy.2) := fun ω => by
      unfold qc; rw [if_neg hb]
    simp only [hq1, hq2, Fintype.sum_option, zero_mul, Finset.sum_const_zero, zero_add, mul_zero]
    have hk : ∀ xy xy' : (Fin a → Bool) × (Fin a → Bool),
        kernel f b (some xy) (some xy') = derivative f b xy.1 xy'.2 / 2 + derivative f b xy'.1 xy.2 / 2 := by
      intro xy xy'; obtain ⟨x, y⟩ := xy; obtain ⟨x', y'⟩ := xy'
      show (derivative f b x y' + derivative f b x' y) / 2 = _
      ring
    simp only [hk, mul_add, Finset.sum_add_distrib]
    rw [fourA (QX M w e.val.1) (QX M w e.val.2) (QY M w e.val.1) (QY M w e.val.2)
        (fun x y => derivative f b x y / 2) (QY_sum M w _) (QX_sum M w _)]
    rw [fourB (QX M w e.val.1) (QX M w e.val.2) (QY M w e.val.1) (QY M w e.val.2)
        (fun x y => derivative f b x y / 2) (QX_sum M w _) (QY_sum M w _)]
    unfold Kp
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    · refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun y _ => by ring)

end core2
end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

def Rt {n : ℕ} (R : PairFunction n) (p q : Fin n) : ℝ := if h : p ≠ q then R (mkEdge p q h) else 0

theorem mkEdge_lt {n : ℕ} (e : Edge n) (h : e.val.1 ≠ e.val.2) : mkEdge e.val.1 e.val.2 h = e := by
  unfold mkEdge; rw [dif_pos e.property]

theorem mkEdge_gt {n : ℕ} (e : Edge n) (h : e.val.2 ≠ e.val.1) : mkEdge e.val.2 e.val.1 h = e := by
  unfold mkEdge; rw [dif_neg (not_lt.2 (le_of_lt e.property))]

theorem Rt_lt {n : ℕ} (R : PairFunction n) (e : Edge n) : Rt R e.val.1 e.val.2 = R e := by
  unfold Rt; rw [dif_pos (ne_of_lt e.property), mkEdge_lt]

theorem Rt_gt {n : ℕ} (R : PairFunction n) (e : Edge n) : Rt R e.val.2 e.val.1 = R e := by
  unfold Rt; rw [dif_pos (ne_of_lt e.property).symm, mkEdge_gt]

theorem weighted_abs_le {ι : Type*} [Fintype ι] (wt X : ι → ℝ) (C : ℝ) (hw : ∀ i, 0 ≤ wt i)
    (hs : ∑ i, wt i = 1) (hX : ∀ i, |X i| ≤ C) : |∑ i, wt i * X i| ≤ C := by
  calc |∑ i, wt i * X i| ≤ ∑ i, |wt i * X i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, wt i * |X i| := by simp [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ i, wt i * C := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hX i) (hw i))
    _ = C := by rw [← Finset.sum_mul, hs, one_mul]

theorem prod_qc_nonneg {a n : ℕ} (M : Edge (a+2) → WGraph n) (w : Fin a ↪ Fin n)
    (χ : Fin n → Color a) : 0 ≤ ∏ u, qc M w u (χ u) :=
  Finset.prod_nonneg (fun u _ => qc_nonneg M w u (χ u))

theorem prod_qc_sum {a n : ℕ} (M : Edge (a+2) → WGraph n) (w : Fin a ↪ Fin n) :
    ∑ χ : Fin n → Color a, ∏ u, qc M w u (χ u) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun u _ => qc_sum M w u)

section core3
variable {a n : ℕ} (f : Rule (a+2)) (M : Edge (a+2) → WGraph n)

theorem pair_side (w : Fin a ↪ Fin n) (R : PairFunction n) :
    ∑ p, ∑ q, (if Adm w (p,q) then Rt R p q * Df f M w p q else 0) =
      2 * ∑ b : Graph a, QB M w b * ∑ χ : Fin n → Color a, (∏ u, qc M w u (χ u)) *
        ∑ e : Edge n, R e * kernel f b (χ e.val.1) (χ e.val.2) := by
  rw [pairs_to_edges]
  have hdiag : ∑ p : Fin n, (if Adm w (p,p) then Rt R p p * Df f M w p p else 0) = 0 := by
    apply Finset.sum_eq_zero; intro p _; rw [if_neg]; intro h; exact h.1 rfl
  rw [hdiag, add_zero]
  simp_rw [test_side]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hA : Adm w (e.val.1, e.val.2) ↔ Avoid w e :=
    ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨ne_of_lt e.property, h.1, h.2⟩⟩
  have hB : Adm w (e.val.2, e.val.1) ↔ Avoid w e :=
    ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨(ne_of_lt e.property).symm, h.2, h.1⟩⟩
  by_cases hav : Avoid w e
  · rw [if_pos (hA.2 hav), if_pos (hB.2 hav), Rt_lt, Rt_gt]
    simp only [if_pos hav]
    unfold Df
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  · rw [if_neg (fun h => hav (hA.1 h)), if_neg (fun h => hav (hB.1 h))]
    simp only [if_neg hav]
    simp

end core3
end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem nat_ineq {a n : ℕ} (hn : 4*(a+2) ≤ n) :
    n.descFactorial a * n.choose 2 ≤ n.descFactorial (a+2) := by
  have hc : n.choose 2 ≤ (n - (a+1)) * (n - a) := by
    have h2 : n.choose 2 * 2 ≤ n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
    obtain ⟨m, rfl⟩ : ∃ m, n = a + 1 + m := ⟨n - (a+1), by omega⟩
    have e1 : a + 1 + m - (a + 1) = m := by omega
    have e2 : a + 1 + m - a = m + 1 := by omega
    have e3 : a + 1 + m - 1 = a + m := by omega
    rw [e1, e2]
    rw [e3] at h2
    have hm : 3 * a + 7 ≤ m := by omega
    have key : (a + 1 + m) * (a + m) ≤ 2 * (m * (m + 1)) := by nlinarith
    omega
  rw [show a + 2 = (a+1) + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_succ]
  calc n.descFactorial a * n.choose 2 ≤ n.descFactorial a * ((n - (a+1)) * (n - a)) :=
        Nat.mul_le_mul_left _ hc
    _ = (n - (a + 1)) * ((n - a) * n.descFactorial a) := by ring

theorem inner_eq_sum {n : ℕ} (hn : 2 ≤ n) (R A : PairFunction n) :
    ∑ e : Edge n, R e * A e = (Fintype.card (Edge n) : ℝ) * inner R A := by
  have hpos : (0 : ℝ) < Fintype.card (Edge n) := by
    rw [card_edge]; exact_mod_cast Nat.choose_pos hn
  unfold inner mean
  field_simp

section core4
variable {a n : ℕ} (f : Rule (a+2)) (M : Edge (a+2) → WGraph n)

theorem core (hn : 4*(a+2) ≤ n) (R : PairFunction n) (c : ℝ)
    (hc : ∀ (b : Graph a) (χ : Fin n → Color a), |inner R (derivativeTest f b χ)| ≤ c) :
    |mean (fun v : Fin (a+2) ↪ Fin n => R (mapEdge v (e01 a)) *
      (phi f (upd (Yof M v) (e01 a) true) - phi f (upd (Yof M v) (e01 a) false)))| ≤ 2 * c := by
  have hn2 : 2 ≤ n := by omega
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc (fun _ => false) (fun _ => none))
  set E : ℝ := (Fintype.card (Edge n) : ℝ) with hE
  have hterm : ∀ v : Fin (a+2) ↪ Fin n, R (mapEdge v (e01 a)) *
      (phi f (upd (Yof M v) (e01 a) true) - phi f (upd (Yof M v) (e01 a) false)) =
      Rt R (v 0) (v 1) * Df f M (anchors v) (v 0) (v 1) := by
    intro v
    rw [delta_eq]
    congr 1
    unfold Rt
    have hne : v 0 ≠ v 1 := fun h => by have := v.injective h; simp [Fin.ext_iff] at this
    rw [dif_pos hne]
    rfl
  unfold mean
  rw [Finset.sum_congr rfl (fun v _ => hterm v)]
  have hdec := emb_decomp (fun w p q => Rt R p q * Df f M w p q)
  rw [hdec]
  simp_rw [pair_side]
  have hb : ∀ w : Fin a ↪ Fin n, |2 * ∑ b : Graph a, QB M w b * ∑ χ : Fin n → Color a,
      (∏ u, qc M w u (χ u)) * ∑ e : Edge n, R e * kernel f b (χ e.val.1) (χ e.val.2)| ≤ 2 * (E * c) := by
    intro w
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine weighted_abs_le _ _ _ (QB_nonneg M w) (QB_sum M w) (fun b => ?_)
    refine weighted_abs_le _ _ _ (prod_qc_nonneg M w) (prod_qc_sum M w) (fun χ => ?_)
    have := inner_eq_sum hn2 R (derivativeTest f b χ)
    rw [show (∑ e : Edge n, R e * kernel f b (χ e.val.1) (χ e.val.2)) =
      ∑ e : Edge n, R e * derivativeTest f b χ e from rfl, this, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hc b χ) (by positivity)
  have hsum : |∑ w : Fin a ↪ Fin n, 2 * ∑ b : Graph a, QB M w b * ∑ χ : Fin n → Color a,
      (∏ u, qc M w u (χ u)) * ∑ e : Edge n, R e * kernel f b (χ e.val.1) (χ e.val.2)| ≤
      (Fintype.card (Fin a ↪ Fin n) : ℝ) * (2 * (E * c)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun w _ => hb w)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardv : (0 : ℝ) < Fintype.card (Fin (a+2) ↪ Fin n) := by
    rw [Fintype.card_embedding_eq]; simp only [Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  rw [abs_div, abs_of_pos hcardv, div_le_iff₀ hcardv]
  refine le_trans hsum ?_
  have hnat := nat_ineq hn
  have hreal : (Fintype.card (Fin a ↪ Fin n) : ℝ) * E ≤ Fintype.card (Fin (a+2) ↪ Fin n) := by
    rw [hE, card_edge, Fintype.card_embedding_eq, Fintype.card_embedding_eq]
    simp only [Fintype.card_fin]
    exact_mod_cast hnat
  nlinarith

end core4

theorem mkEdge_comm {n : ℕ} (p q : Fin n) (h : p ≠ q) : mkEdge p q h = mkEdge q p h.symm := by
  unfold mkEdge
  rcases lt_or_gt_of_ne h with hl | hg
  · rw [dif_pos hl, dif_neg (not_lt.2 hl.le)]
  · rw [dif_neg (not_lt.2 hg.le), dif_pos hg]

theorem mapEdge_comp {s m n : ℕ} (u : Fin s ↪ Fin m) (v : Fin m ↪ Fin n) (e : Edge s) :
    mapEdge (u.trans v) e = mapEdge v (mapEdge u e) := by
  unfold mapEdge
  conv_rhs => unfold mkEdge
  by_cases h : u e.val.1 < u e.val.2
  · simp only [dif_pos h]; rfl
  · simp only [dif_neg h]
    rw [mkEdge_comm]; rfl

theorem mapEdge_refl {n : ℕ} (e : Edge n) : mapEdge (Function.Embedding.refl (Fin n)) e = e := by
  unfold mapEdge; exact mkEdge_lt e _

def embShift {s n : ℕ} (σ : Equiv.Perm (Fin s)) : (Fin s ↪ Fin n) ≃ (Fin s ↪ Fin n) where
  toFun v := σ.toEmbedding.trans v
  invFun v := σ.symm.toEmbedding.trans v
  left_inv v := by ext; simp
  right_inv v := by ext; simp

theorem exists_perm01 {a : ℕ} (e : Edge (a+2)) :
    ∃ σ : Equiv.Perm (Fin (a+2)), σ 0 = e.val.1 ∧ σ 1 = e.val.2 := by
  set p := e.val.1; set q := e.val.2
  have hpq : p ≠ q := ne_of_lt e.property
  refine ⟨(Equiv.swap 0 p) * (Equiv.swap 1 (Equiv.swap 0 p q)), ?_, ?_⟩
  · have h01 : (0 : Fin (a+2)) ≠ 1 := by simp [Fin.ext_iff]
    have h0q : (0 : Fin (a+2)) ≠ Equiv.swap 0 p q := by
      intro h
      have : Equiv.swap 0 p (Equiv.swap 0 p q) = Equiv.swap 0 p 0 := by rw [← h]
      simp at this
      exact hpq this.symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h01 h0q, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

theorem step_bound {a n : ℕ} (f : Rule (a+2)) (hn : 4*(a+2) ≤ n)
    (hsym : ∀ (Y : WGraph (a+2)) (σ : Equiv.Perm (Fin (a+2))), phi f (inducedW Y σ.toEmbedding) = phi f Y)
    (R : PairFunction n) (c : ℝ)
    (hc : ∀ (b : Graph a) (χ : Fin n → Color a), |inner R (derivativeTest f b χ)| ≤ c)
    (M : Edge (a+2) → WGraph n) (e : Edge (a+2)) :
    |mean (fun v : Fin (a+2) ↪ Fin n => R (mapEdge v e) *
      (phi f (upd (Yof M v) e true) - phi f (upd (Yof M v) e false)))| ≤ 2 * c := by
  obtain ⟨σ, h0, h1⟩ := exists_perm01 e
  have hσe : mapEdge σ.toEmbedding (e01 a) = e := by
    have key : ∀ (p q : Fin (a+2)) (h1 : p = e.val.1) (h2 : q = e.val.2) (h : p ≠ q),
        mkEdge p q h = e := by
      rintro p q rfl rfl h; exact mkEdge_lt e h
    exact key _ _ h0 h1 _
  have hinj : ∀ e' : Edge (a+2), mapEdge σ.toEmbedding e' = e ↔ e' = e01 a := by
    intro e'
    constructor
    · intro h
      have h2 : mapEdge σ.symm.toEmbedding (mapEdge σ.toEmbedding e') =
          mapEdge σ.symm.toEmbedding (mapEdge σ.toEmbedding (e01 a)) := by rw [h, hσe]
      rw [← mapEdge_comp, ← mapEdge_comp] at h2
      have hid : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl _ := by
        ext; simp
      rw [hid, mapEdge_refl, mapEdge_refl] at h2
      exact h2
    · rintro rfl; exact hσe
  let M' : Edge (a+2) → WGraph n := fun e' => M (mapEdge σ.toEmbedding e')
  have hY : ∀ (v : Fin (a+2) ↪ Fin n) (t : Bool),
      inducedW (upd (Yof M v) e t) σ.toEmbedding = upd (Yof M' (embShift σ v)) (e01 a) t := by
    intro v t
    funext e'
    unfold inducedW upd Yof
    by_cases he : e' = e01 a
    · subst he
      rw [hσe, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => he ((hinj e').1 h)), Function.update_of_ne he]
      simp only [M', embShift, Equiv.coe_fn_mk]
      rw [mapEdge_comp]
  have hR : ∀ v : Fin (a+2) ↪ Fin n, R (mapEdge v e) = R (mapEdge (embShift σ v) (e01 a)) := by
    intro v
    simp only [embShift, Equiv.coe_fn_mk]
    rw [mapEdge_comp, hσe]
  have hcore := core f M' hn R c hc
  have heq : mean (fun v : Fin (a+2) ↪ Fin n => R (mapEdge v e) *
      (phi f (upd (Yof M v) e true) - phi f (upd (Yof M v) e false))) =
      mean (fun v : Fin (a+2) ↪ Fin n => R (mapEdge v (e01 a)) *
      (phi f (upd (Yof M' v) (e01 a) true) - phi f (upd (Yof M' v) (e01 a) false))) := by
    unfold mean
    congr 1
    refine Fintype.sum_equiv (embShift σ) _ _ (fun v => ?_)
    rw [← hsym (upd (Yof M v) e true) σ, ← hsym (upd (Yof M v) e false) σ, hY, hY, hR]
  rw [heq]; exact hcore

end TestingEstimation.Dense.FBc

noncomputable section
open Finset

namespace TestingEstimation.Dense.FBc
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

theorem mean_sub {α : Type*} [Fintype α] (F G : α → ℝ) :
    mean (fun x => F x - G x) = mean F - mean G := by
  unfold mean; rw [Finset.sum_sub_distrib, sub_div]

def MiH {a n : ℕ} (W Z : WGraph n) (i : ℕ) : Edge (a+2) → WGraph n :=
  fun e => if ((Fintype.equivFin (Edge (a+2))) e).val < i then W else Z

def rhoH {a n : ℕ} (f : Rule (a+2)) (W Z : WGraph n) (i : ℕ) : ℝ :=
  mean (fun v : Fin (a+2) ↪ Fin n => phi f (Yof (MiH W Z i) v))

theorem rej_bound {a n : ℕ} (f : Rule (a+2)) (hn : 4*(a+2) ≤ n)
    (hsym : ∀ (Y : WGraph (a+2)) (σ : Equiv.Perm (Fin (a+2))), phi f (inducedW Y σ.toEmbedding) = phi f Y)
    (hmult : Multiaffine (phi f)) (W Z : WGraph n) (c : ℝ)
    (hc : ∀ (b : Graph a) (χ : Fin n → Color a),
      |inner (values W - values Z) (derivativeTest f b χ)| ≤ c) :
    |rejection f W - rejection f Z| ≤ 2 * (Nat.choose (a+2) 2 : ℝ) * c := by
  let idx := Fintype.equivFin (Edge (a+2))
  let Mi : ℕ → Edge (a+2) → WGraph n := fun i => MiH W Z i
  let ρ : ℕ → ℝ := fun i => rhoH f W Z i
  have hK : rhoH f W Z (Fintype.card (Edge (a+2))) = rejection f W := by
    unfold rhoH rejection
    refine congrArg mean (funext (fun v => ?_))
    refine congrArg (phi f) (funext (fun e => ?_))
    simp only [Yof, MiH, inducedW]
    rw [if_pos (Fin.isLt _)]
  have h0 : rhoH f W Z 0 = rejection f Z := by
    unfold rhoH rejection
    refine congrArg mean (funext (fun v => ?_))
    refine congrArg (phi f) (funext (fun e => ?_))
    simp only [Yof, MiH, inducedW]
    rw [if_neg (Nat.not_lt_zero _)]
  have hstep : ∀ i ∈ Finset.range (Fintype.card (Edge (a+2))), |ρ (i+1) - ρ i| ≤ 2 * c := by
    intro i hi
    rw [Finset.mem_range] at hi
    set e := idx.symm ⟨i, hi⟩ with he
    have hidx : (idx e).val = i := by rw [he, Equiv.apply_symm_apply]
    have hpt : ∀ v : Fin (a+2) ↪ Fin n,
        phi f (Yof (Mi (i+1)) v) - phi f (Yof (Mi i) v) =
          (values W - values Z) (mapEdge v e) *
            (phi f (upd (Yof (Mi i) v) e true) - phi f (upd (Yof (Mi i) v) e false)) := by
      intro v
      have hA : Yof (Mi (i+1)) v = Function.update (Yof (Mi i) v) e (W (mapEdge v e)) := by
        funext e'
        by_cases h : e' = e
        · subst h; rw [Function.update_self]; simp only [Yof, Mi, MiH]
          rw [if_pos (by rw [hidx]; omega)]
        · rw [Function.update_of_ne h]
          simp only [Yof, Mi, MiH]
          have : (idx e').val ≠ i := by
            intro h'; apply h; rw [he]; apply idx.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h'
          by_cases hlt : (idx e').val < i
          · rw [if_pos (show (idx e').val < i + 1 by omega), if_pos hlt]
          · rw [if_neg (show ¬ (idx e').val < i + 1 by omega), if_neg hlt]
      have hB : Yof (Mi i) v = Function.update (Yof (Mi i) v) e (Z (mapEdge v e)) := by
        funext e'
        by_cases h : e' = e
        · subst h; rw [Function.update_self]; simp only [Yof, Mi, MiH]
          rw [if_neg (by rw [hidx]; omega)]
        · rw [Function.update_of_ne h]
      have hm1 := hmult (Yof (Mi i) v) e (W (mapEdge v e))
      have hm2 := hmult (Yof (Mi i) v) e (Z (mapEdge v e))
      rw [← hA] at hm1
      rw [← hB] at hm2
      rw [hm1, hm2]
      simp only [upd, if_true, Bool.false_eq_true, if_false, Pi.sub_apply, values]
      ring
    have hmean : ρ (i+1) - ρ i = mean (fun v : Fin (a+2) ↪ Fin n => (values W - values Z) (mapEdge v e) *
            (phi f (upd (Yof (Mi i) v) e true) - phi f (upd (Yof (Mi i) v) e false))) := by
      simp only [ρ, rhoH]
      rw [← mean_sub]
      congr 1; funext v; exact hpt v
    rw [hmean]
    exact step_bound f hn hsym _ c hc (Mi i) e
  have htel : rejection f W - rejection f Z = ∑ i ∈ Finset.range (Fintype.card (Edge (a+2))), (ρ (i+1) - ρ i) := by
    rw [Finset.sum_range_sub (f := ρ), show ρ (Fintype.card (Edge (a+2))) = rejection f W from hK,
      show ρ 0 = rejection f Z from h0]
  rw [htel]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, card_edge]
  ring_nf; exact le_refl _

end TestingEstimation.Dense.FBc

open TestingEstimation.Dense in
theorem solution {a n : ℕ} (hn : 4*(a+2) ≤ n) (f : Rule (a+2))
    (hf : SymmetricRule f) (G : Graph n) (W Z : WGraph n) :
    |rejection f W - rejection f Z| ≤
      2 * (Nat.choose (a+2) 2 : ℝ) * correlation (tests f G) (values W - values Z) ∧
    |energy f G W - energy f G Z| ≤
      (1 + 4 * (Nat.choose (a+2) 2 : ℝ)) *
        correlation (tests f G) (values W - values Z) := by
  obtain ⟨hsym, hmult, -, -, -⟩ := weighted_rejection (s := a+2) (n := n) (by omega) (by omega) f hf
  set R := values W - values Z with hR
  set c := correlation (tests f G) R with hcdef
  have hbdd : BddAbove {x | ∃ A ∈ tests f G, x = |TestingEstimation.Dense.inner R A|} := by
    apply Set.Finite.bddAbove
    apply Set.Finite.subset ((tests f G).image (fun A => |TestingEstimation.Dense.inner R A|)).finite_toSet
    rintro x ⟨A, hA, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨A, hA, rfl⟩
  have hmem : ∀ A ∈ tests f G, |TestingEstimation.Dense.inner R A| ≤ c := fun A hA => le_csSup hbdd ⟨A, hA, rfl⟩
  have hc : ∀ (b : Graph a) (χ : Fin n → Color a), |TestingEstimation.Dense.inner R (derivativeTest f b χ)| ≤ c := by
    intro b χ
    apply hmem
    unfold tests
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨(b, χ), Finset.mem_univ _, rfl⟩
  have h1 := TestingEstimation.Dense.FBc.rej_bound f hn hsym hmult W Z c hc
  refine ⟨h1, ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hcost := (affine_edit_cost hn2 G).1
  have hcd : cost G W - cost G Z = TestingEstimation.Dense.inner R (fun e => 1 - 2 * bit (G e)) := by
    rw [(hcost W).2.2, (hcost Z).2.2]
    unfold TestingEstimation.Dense.inner mean
    rw [add_sub_add_left_eq_sub, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [hR, Pi.sub_apply]; ring
  have hcb : |cost G W - cost G Z| ≤ c := by
    rw [hcd]; apply hmem; unfold tests; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have : energy f G W - energy f G Z = (cost G W - cost G Z) + 2 * (rejection f W - rejection f Z) := by
    unfold energy; ring
  rw [this]
  calc |(cost G W - cost G Z) + 2 * (rejection f W - rejection f Z)|
      ≤ |cost G W - cost G Z| + |2 * (rejection f W - rejection f Z)| := abs_add_le _ _
    _ = |cost G W - cost G Z| + 2 * |rejection f W - rejection f Z| := by rw [abs_mul, abs_two]
    _ ≤ c + 2 * (2 * (Nat.choose (a+2) 2 : ℝ) * c) := by gcongr
    _ = (1 + 4 * (Nat.choose (a+2) 2 : ℝ)) * c := by ring
