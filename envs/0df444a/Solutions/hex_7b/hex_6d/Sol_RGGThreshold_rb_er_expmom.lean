-- Prove2me | solution 1 for RGGThreshold.rb_er_expmom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:15:30.699676+00:00
-- url     : https://prove2.me/submissions/be3ddef4-dd1f-40a1-9c93-5198a0924c87

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

open Finset

namespace RBE

noncomputable def wB (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
noncomputable def xiB (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

lemma exp_le_quad {y : ℝ} (hy : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hy
  have := (abs_le.mp this).2
  linarith

lemma mgf_step (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : |c| ≤ 1) :
    ∑ b : Bool, wB p b * Real.exp (c * xiB p b - p * c ^ 2) ≤ 1 := by
  have h1 : |c * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - p)]
    nlinarith [abs_nonneg c]
  have h2 : |c * (0 - p)| ≤ 1 := by
    rw [abs_mul, zero_sub, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg c]
  have e1 := exp_le_quad h1
  have e2 := exp_le_quad h2
  have key : ∑ b : Bool, wB p b * Real.exp (c * xiB p b - p * c ^ 2)
      = (p * Real.exp (c * (1 - p)) + (1 - p) * Real.exp (c * (0 - p))) * Real.exp (-(p * c ^ 2)) := by
    simp only [Fintype.sum_bool, wB, xiB, if_true, Bool.false_eq_true, if_false, sub_eq_add_neg,
      Real.exp_add]
    ring
  rw [key]
  have hle : p * Real.exp (c * (1 - p)) + (1 - p) * Real.exp (c * (0 - p)) ≤ 1 + p * c ^ 2 := by
    have := mul_le_mul_of_nonneg_left e1 hp0
    have := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ 1 - p)
    nlinarith [sq_nonneg c, mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1 - p)]
  have hexp : 1 + p * c ^ 2 ≤ Real.exp (p * c ^ 2) := by
    have := Real.add_one_le_exp (p * c ^ 2); linarith
  calc _ ≤ Real.exp (p * c ^ 2) * Real.exp (-(p * c ^ 2)) :=
        mul_le_mul_of_nonneg_right (hle.trans hexp) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem supermart_fin (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ (m : ℕ)
    (c : Fin m → (Fin m → Bool) → ℝ), (∀ t x, |c t x| ≤ 1) →
    (∀ t x y, (∀ s, s < t → x s = y s) → c t x = c t y) →
    ∑ x : Fin m → Bool, (∏ t, wB p (x t)) *
      Real.exp (∑ t, (c t x * xiB p (x t) - p * (c t x) ^ 2)) ≤ 1 := by
  intro m
  induction m with
  | zero => intro c _ _; simp
  | succ m ih =>
    intro c hc1 hcp

    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]

    set c0 := c 0 (fun _ => false) with hc0
    have hc0' : ∀ x, c 0 x = c0 := fun x => hcp 0 x _ (fun s hs => absurd hs (Fin.not_lt_zero s))
    have inner : ∀ b : Bool, ∑ x' : Fin m → Bool,
        (∏ t, wB p ((Fin.cons b x' : Fin (m+1) → Bool) t)) *
          Real.exp (∑ t, (c t (Fin.cons b x') * xiB p ((Fin.cons b x' : Fin (m+1) → Bool) t) -
            p * (c t (Fin.cons b x')) ^ 2))
        ≤ wB p b * Real.exp (c0 * xiB p b - p * c0 ^ 2) := by
      intro b
      have := ih (fun t x' => c t.succ (Fin.cons b x')) (fun t x' => hc1 _ _)
        (fun t x y hxy => by
          apply hcp
          intro s hs
          cases s using Fin.cases with
          | zero => simp
          | succ s' =>
            simp only [Fin.cons_succ]
            exact hxy s' (Fin.succ_lt_succ_iff.mp hs))
      calc _ = ∑ x' : Fin m → Bool, (wB p b * Real.exp (c0 * xiB p b - p * c0 ^ 2)) *
            ((∏ t, wB p (x' t)) * Real.exp (∑ t : Fin m, (c t.succ (Fin.cons b x') * xiB p (x' t) -
              p * (c t.succ (Fin.cons b x')) ^ 2))) := by
            refine Finset.sum_congr rfl (fun x' _ => ?_)
            rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Real.exp_add, hc0']
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
        _ = (wB p b * Real.exp (c0 * xiB p b - p * c0 ^ 2)) * ∑ x' : Fin m → Bool,
            ((∏ t, wB p (x' t)) * Real.exp (∑ t : Fin m, (c t.succ (Fin.cons b x') * xiB p (x' t) -
              p * (c t.succ (Fin.cons b x')) ^ 2))) := by rw [Finset.mul_sum]
        _ ≤ _ := by
            have hw : 0 ≤ wB p b * Real.exp (c0 * xiB p b - p * c0 ^ 2) :=
              mul_nonneg (by unfold wB; split_ifs <;> linarith) (Real.exp_pos _).le
            simpa using mul_le_mul_of_nonneg_left this hw
    calc _ ≤ ∑ b : Bool, wB p b * Real.exp (c0 * xiB p b - p * c0 ^ 2) :=
          Finset.sum_le_sum (fun b _ => inner b)
      _ ≤ 1 := mgf_step p c0 hp0 hp1 (hc1 0 _)

lemma wB_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ wB p b := by
  unfold wB; split_ifs <;> linarith

theorem supermart_rank {α : Type*} [Fintype α] [DecidableEq α] (r : α → ℕ) (hr : Function.Injective r)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : α → (α → Bool) → ℝ) (hc1 : ∀ a x, |c a x| ≤ 1)
    (hcp : ∀ a x y, (∀ b, r b < r a → x b = y b) → c a x = c a y) :
    ∑ x : α → Bool, (∏ a, wB p (x a)) *
      Real.exp (∑ a, (c a x * xiB p (x a) - p * (c a x) ^ 2)) ≤ 1 := by
  classical
  let _ : LinearOrder α := LinearOrder.lift' r hr
  let e := Fintype.orderIsoFinOfCardEq α (rfl : Fintype.card α = Fintype.card α)
  have H := supermart_fin p hp0 hp1 (Fintype.card α) (fun t y => c (e t) (fun a => y (e.symm a)))
    (fun t y => hc1 _ _) (fun t y y' hyy => by
      apply hcp
      intro b hb
      have hb' : b < e t := hb
      apply hyy
      have := e.symm.lt_iff_lt.mpr hb'
      simpa using this)
  rw [← (Equiv.arrowCongr e.toEquiv (Equiv.refl Bool)).sum_comp]
  convert H using 2 with y
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  congr 1
  · exact (Fintype.prod_equiv e.toEquiv _ _ (fun t => by simp)).symm
  · congr 1
    exact (Fintype.sum_equiv e.toEquiv _ _ (fun t => by simp; rfl)).symm

theorem cs_step {α : Type*} [Fintype α] [DecidableEq α] (r : α → ℕ) (hr : Function.Injective r)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : α → (α → Bool) → ℝ)
    (hFp : ∀ a x y, (∀ b, r b < r a → x b = y b) → F a x = F a y)
    (E : (α → Bool) → Prop) [DecidablePred E] (Γ : (α → Bool) → ℝ)
    (hE : ∀ x, E x → (∀ a, |F a x| ≤ 1 / 2) ∧ ∑ a, 4 * p * (F a x) ^ 2 ≤ Γ x) :
    ∑ x : α → Bool, (∏ a, wB p (x a)) *
      (if E x then Real.exp (∑ a, F a x * xiB p (x a)) else 0) ≤
    Real.sqrt (∑ x : α → Bool, (∏ a, wB p (x a)) * (if E x then Real.exp (Γ x) else 0)) := by
  classical
  set c' : α → (α → Bool) → ℝ := fun a x => if |F a x| ≤ 1 / 2 then F a x else 0 with hc'
  have hc'p : ∀ a x y, (∀ b, r b < r a → x b = y b) → c' a x = c' a y := by
    intro a x y h; simp only [hc', hFp a x y h]
  have hc'1 : ∀ a x, |2 * c' a x| ≤ 1 := by
    intro a x; simp only [hc']; split_ifs with h
    · rw [abs_mul]; norm_num; linarith
    · simp
  have hA := supermart_rank r hr p hp0 hp1 (fun a x => 2 * c' a x) hc'1
    (fun a x y h => by simp only [hc'p a x y h])
  set W : (α → Bool) → ℝ := fun x => ∏ a, wB p (x a) with hW
  have hW0 : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg (fun a _ => wB_nonneg hp0 hp1 _)
  set U : (α → Bool) → ℝ := fun x => ∑ a, c' a x * xiB p (x a) with hU
  set Ψ : (α → Bool) → ℝ := fun x => ∑ a, 4 * p * (c' a x) ^ 2 with hΨ
  set f : (α → Bool) → ℝ := fun x => Real.sqrt (W x) * Real.exp (U x - Ψ x / 2) with hf
  set g : (α → Bool) → ℝ := fun x => Real.sqrt (W x) * (if E x then Real.exp (Ψ x / 2) else 0)
    with hg
  have hfg : ∀ x, W x * (if E x then Real.exp (∑ a, F a x * xiB p (x a)) else 0) = f x * g x := by
    intro x
    by_cases hx : E x
    · have hc'F : ∀ a, c' a x = F a x := fun a => by simp only [hc', if_pos ((hE x hx).1 a)]
      simp only [if_pos hx, hf, hg]
      rw [show Real.sqrt (W x) * Real.exp (U x - Ψ x / 2) * (Real.sqrt (W x) * Real.exp (Ψ x / 2))
          = (Real.sqrt (W x) * Real.sqrt (W x)) * (Real.exp (U x - Ψ x / 2) * Real.exp (Ψ x / 2))
          by ring, Real.mul_self_sqrt (hW0 x), ← Real.exp_add]
      congr 2
      simp only [hU, hc'F]; ring
    · simp [hx, hg]
  have hf2 : ∑ x, f x ^ 2 ≤ 1 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun x _ => ?_)) hA
    have h1 : ∑ a, (2 * c' a x * xiB p (x a) - p * (2 * c' a x) ^ 2) = 2 * U x - Ψ x := by
      simp only [hU, hΨ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [h1]
    simp only [hf, mul_pow]
    rw [Real.sq_sqrt (hW0 x), sq, ← Real.exp_add]
    congr 1; congr 1; ring
  have hg2 : ∑ x, g x ^ 2 ≤ ∑ x, W x * (if E x then Real.exp (Γ x) else 0) := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    simp only [hg, mul_pow, Real.sq_sqrt (hW0 x)]
    apply mul_le_mul_of_nonneg_left _ (hW0 x)
    by_cases hx : E x
    · simp only [if_pos hx]
      rw [sq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc'F : ∀ a, c' a x = F a x := fun a => by simp only [hc', if_pos ((hE x hx).1 a)]
      have := (hE x hx).2
      simp only [hΨ, hc'F]; linarith
    · simp [hx]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  calc _ = ∑ x, f x * g x := Finset.sum_congr rfl (fun x _ => hfg x)
    _ ≤ |∑ x, f x * g x| := le_abs_self _
    _ ≤ Real.sqrt ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) := Real.abs_le_sqrt hcs
    _ ≤ Real.sqrt (1 * ∑ x, W x * (if E x then Real.exp (Γ x) else 0)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hf2 hg2 (Finset.sum_nonneg (fun x _ => sq_nonneg _)) zero_le_one
    _ = _ := by rw [one_mul]

end RBE

open Finset

namespace RBE

abbrev Pr (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

def rk {n : ℕ} (q : Pr n) : ℕ := q.1.2.val * (n + 1) + (n - q.1.1.val)

lemma rk_inj (n : ℕ) : Function.Injective (rk (n := n)) := by
  intro q q' h
  unfold rk at h
  have hq1 : n - q.1.1.val < n + 1 := by omega
  have hq1' : n - q'.1.1.val < n + 1 := by omega
  have hd := congrArg (· / (n + 1)) h
  have hm := congrArg (· % (n + 1)) h
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq1, zero_add,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq1', zero_add] at hd
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq1,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq1'] at hm
  have h1 : q.1.1 = q'.1.1 := Fin.ext (by have := q.1.1.isLt; have := q'.1.1.isLt; omega)
  have h2 : q.1.2 = q'.1.2 := Fin.ext hd
  exact Subtype.ext (Prod.ext h1 h2)

lemma rk_lt {n : ℕ} (q q' : Pr n) (h : q.1.2 < q'.1.2 ∨ (q.1.2 = q'.1.2 ∧ q'.1.1 < q.1.1)) :
    rk q < rk q' := by
  unfold rk
  have hu := q.1.1.isLt; have ha := q'.1.1.isLt
  rcases h with h | ⟨h1, h2⟩
  · have hv : q.1.2.val + 1 ≤ q'.1.2.val := h
    have : (q.1.2.val + 1) * (n + 1) ≤ q'.1.2.val * (n + 1) := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, one_mul] at this
    omega
  · rw [h1]; have : q'.1.1.val < q.1.1.val := h2; omega

def gx {n : ℕ} (x : Pr n → Bool) : SimpleGraph (Fin n) where
  Adj i j := (∃ h : i < j, x ⟨(i, j), h⟩ = true) ∨ (∃ h : j < i, x ⟨(j, i), h⟩ = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

lemma gx_adj_lt {n : ℕ} (x : Pr n → Bool) (i j : Fin n) (h : i < j) :
    (gx x).Adj i j ↔ x ⟨(i, j), h⟩ = true := by
  constructor
  · rintro (⟨_, h'⟩ | ⟨h2, _⟩)
    · exact h'
    · exact absurd (h.trans h2) (lt_irrefl _)
  · intro h'; exact Or.inl ⟨h, h'⟩

lemma cadj_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    RGGThreshold.centredAdj p H i j = RGGThreshold.centredAdj p H j i := by
  unfold RGGThreshold.centredAdj
  by_cases h : H.Adj i j
  · simp [h, H.adj_symm h]
  · have h' : ¬ H.Adj j i := fun h2 => h (H.adj_symm h2)
    simp [h, h']

lemma cadj_gx_lt {n : ℕ} (p : ℝ) (x : Pr n → Bool) (i j : Fin n) (h : i < j) :
    RGGThreshold.centredAdj p (gx x) i j = xiB p (x ⟨(i, j), h⟩) := by
  unfold RGGThreshold.centredAdj xiB
  by_cases hx : x ⟨(i, j), h⟩ = true
  · simp [(gx_adj_lt x i j h).mpr hx, hx]
  · have : ¬ (gx x).Adj i j := fun h2 => hx ((gx_adj_lt x i j h).mp h2)
    simp [this, hx]

lemma cadj_gx_pr {n : ℕ} (p : ℝ) (x : Pr n → Bool) (q : Pr n) :
    RGGThreshold.centredAdj p (gx x) q.1.1 q.1.2 = xiB p (x q) := cadj_gx_lt p x _ _ q.2

lemma cadj_congr {n : ℕ} (p : ℝ) (x y : Pr n → Bool) (q : Pr n)
    (hxy : ∀ b, rk b < rk q → x b = y b) (u v : Fin n) (huv : u < v)
    (hcol : v < q.1.2 ∨ (v = q.1.2 ∧ q.1.1 < u)) :
    RGGThreshold.centredAdj p (gx x) u v = RGGThreshold.centredAdj p (gx y) u v := by
  rw [cadj_gx_lt p x u v huv, cadj_gx_lt p y u v huv, hxy _ (rk_lt ⟨(u, v), huv⟩ q hcol)]

open Classical in

noncomputable def gxInv {n : ℕ} (H : SimpleGraph (Fin n)) : Pr n → Bool := fun q => decide (H.Adj q.1.1 q.1.2)

lemma gx_gxInv {n : ℕ} (H : SimpleGraph (Fin n)) : gx (gxInv H) = H := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gx_adj_lt _ i j h]; simp [gxInv]
  · simp
  · rw [(gx (gxInv H)).adj_comm, gx_adj_lt _ j i h, H.adj_comm]; simp [gxInv]

lemma gxInv_gx {n : ℕ} (x : Pr n → Bool) : gxInv (gx x) = x := by
  funext q
  have := gx_adj_lt x q.1.1 q.1.2 q.2
  simp only [gxInv]
  cases hq : x q <;> simp_all

noncomputable def gxEquiv (n : ℕ) : (Pr n → Bool) ≃ SimpleGraph (Fin n) where
  toFun := gx
  invFun := gxInv
  left_inv := gxInv_gx
  right_inv := gx_gxInv

open Classical in
lemma erWeight_gx {n : ℕ} (p : ℝ) (x : Pr n → Bool) :
    RGGDetect.erWeight p (gx x) = ∏ q, wB p (x q) := by
  unfold RGGDetect.erWeight
  symm
  refine Finset.prod_bij (fun q _ => s(q.1.1, q.1.2)) ?_ ?_ ?_ ?_
  · intro q _
    simp [RGGDetect.edgeSlots, Sym2.mk_isDiag_iff, ne_of_lt q.2]
  · intro q _ q' _ h
    rcases Sym2.mk_eq_mk_iff.mp h with h | h
    · exact Subtype.ext h
    · have h1 : q.1.1 = q'.1.2 := congrArg Prod.fst h
      have h2 : q.1.2 = q'.1.1 := congrArg Prod.snd h
      have := q.2; rw [h1, h2] at this
      exact absurd this (lt_asymm q'.2)
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      simp only [RGGDetect.edgeSlots, Finset.mem_filter, Finset.mem_univ, true_and,
        Sym2.mk_isDiag_iff] at he
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨⟨(a, b), h⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), h⟩, Finset.mem_univ _, Sym2.eq_swap⟩
  · intro q _
    simp only [SimpleGraph.mem_edgeSet, wB]
    rw [gx_adj_lt x _ _ q.2]
    cases x q <;> simp

lemma er_sum_eq {n : ℕ} (p : ℝ) (g : SimpleGraph (Fin n) → ℝ) :
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * g H =
      ∑ x : Pr n → Bool, (∏ q, wB p (x q)) * g (gx x) := by
  rw [← (gxEquiv n).sum_comp]
  exact Finset.sum_congr rfl (fun x _ => by rw [show (gxEquiv n) x = gx x from rfl, erWeight_gx])

end RBE

open Finset

namespace RBE
variable {n : ℕ}

def Ltri (A : Fin n → Fin n → ℝ) (a l : Fin n) : ℝ :=
  ∑ j, if a < j ∧ j < l then A a j * A j l else 0

lemma ite_mul_sum {ι : Type*} [Fintype ι] (c : Prop) [Decidable c] (x : ℝ) (g : ι → ℝ) :
    (if c then x * ∑ j, g j else 0) = ∑ j, if c then x * g j else 0 := by
  split_ifs <;> simp [Finset.mul_sum]

lemma I1 (A : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then A i j * A j k * A i k else 0) =
      ∑ a, ∑ l, if a < l then A a l * Ltri A a l else 0 := by
  unfold Ltri
  simp only [ite_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  simp only [Fin.lt_def]
  split_ifs <;> first | ring1 | (exfalso; omega)

lemma sw12 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
lemma sw23 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
lemma sw34 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

lemma ite_mul_sum2 (c : Prop) [Decidable c] (x : ℝ) (C : Fin n → Fin n → Prop) [DecidableRel C]
    (X : Fin n → Fin n → ℝ) :
    (if c then x * ∑ b, ∑ d, (if C b d then X b d else 0) else 0) =
      ∑ b, ∑ d, if c ∧ C b d then x * X b d else 0 := by
  by_cases hc : c <;> simp [hc, Finset.mul_sum]

def R4 (A : Fin n → Fin n → ℝ) (a l : Fin n) : ℝ :=
  ∑ b, ∑ c, if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then A b l * (A a c * A b c) else 0

lemma I2 (A : Fin n → Fin n → ℝ) (hA : ∀ u v, A u v = A v u) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ j < k ∧ k < l then
      A i j * A j k * A k l * A l i + A i j * A j l * A l k * A k i +
        A i k * A k j * A j l * A l i else 0) =
      ∑ a, ∑ l, if a < l then A a l * R4 A a l else 0 := by
  have e : ∀ i j k l : Fin n, (if i < j ∧ j < k ∧ k < l then
      A i j * A j k * A k l * A l i + A i j * A j l * A l k * A k i +
        A i k * A k j * A j l * A l i else 0) =
      (if i < j ∧ j < k ∧ k < l then A i l * A k l * A i j * A k j else 0) +
      (if i < j ∧ j < k ∧ k < l then A j l * A k l * A j i * A k i else 0) +
      (if i < j ∧ j < k ∧ k < l then A i l * A j l * A i k * A j k else 0) := by
    intro i j k l
    split_ifs
    · rw [hA l i, hA j k, hA i j, hA l k, hA k j]; ring1
    · ring1
  simp only [e, Finset.sum_add_distrib]
  have hR : (∑ a, ∑ l, if a < l then A a l * R4 A a l else 0) =
      ∑ a, ∑ l, ∑ b, ∑ c, ((if a < c ∧ c < b ∧ b < l then A a l * A b l * A a c * A b c else 0) +
        (if c < a ∧ a < b ∧ b < l then A a l * A b l * A a c * A b c else 0) +
        (if a < b ∧ b < c ∧ c < l then A a l * A b l * A a c * A b c else 0)) := by
    unfold R4
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [ite_mul_sum2]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff]
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [hR]
  simp only [Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [sw34, sw23, sw34]
  · rw [sw12, sw34, sw23, sw34]
  · rw [sw34, sw23]
lemma tw12 (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
lemma tw23 (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

def Rd (A : Fin n → Fin n → ℝ) (a l : Fin n) : ℝ :=
  ∑ b, ∑ c, ((if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then A b l * (A a b * A a c * A b c) else 0) +
    (if a < b ∧ b < c ∧ c < l then
      A b l * (A c l * (A a b * A a c + A a b * A b c + A a c * A b c)) else 0))

lemma I3 (A : Fin n → Fin n → ℝ) (hA : ∀ u v, A u v = A v u) :
    (∑ i, ∑ j, ∑ k, ∑ l, if i < j ∧ j < k ∧ k < l then
      A i k * A i l * A j k * A j l * A k l + A i j * A i l * A j k * A j l * A k l +
        A i j * A i k * A j k * A j l * A k l + A i j * A i k * A i l * A j l * A k l +
        A i j * A i k * A i l * A j k * A k l + A i j * A i k * A i l * A j k * A j l else 0) =
      ∑ a, ∑ l, if a < l then A a l * Rd A a l else 0 := by
  have e : ∀ i j k l : Fin n, (if i < j ∧ j < k ∧ k < l then
      A i k * A i l * A j k * A j l * A k l + A i j * A i l * A j k * A j l * A k l +
        A i j * A i k * A j k * A j l * A k l + A i j * A i k * A i l * A j l * A k l +
        A i j * A i k * A i l * A j k * A k l + A i j * A i k * A i l * A j k * A j l else 0) =
      (if i < j ∧ j < k ∧ k < l then A i l * A j l * A k l * A i k * A j k else 0) +
      (if i < j ∧ j < k ∧ k < l then A i l * A j l * A k l * A i j * A j k else 0) +
      (if i < j ∧ j < k ∧ k < l then A j l * A k l * A j k * A j i * A k i else 0) +
      (if i < j ∧ j < k ∧ k < l then A i l * A j l * A k l * A i j * A i k else 0) +
      (if i < j ∧ j < k ∧ k < l then A i l * A k l * A i k * A i j * A k j else 0) +
      (if i < j ∧ j < k ∧ k < l then A i l * A j l * A i j * A i k * A j k else 0) := by
    intro i j k l
    split_ifs
    · rw [hA j i, hA k i, hA k j]; ring1
    · ring1
  simp only [e, Finset.sum_add_distrib]
  have hR : (∑ a, ∑ l, if a < l then A a l * Rd A a l else 0) =
      ∑ a, ∑ l, ∑ b, ∑ c,
        ((if a < b ∧ b < c ∧ c < l then A a l * A b l * A c l * A a c * A b c else 0) +
        (if a < b ∧ b < c ∧ c < l then A a l * A b l * A c l * A a b * A b c else 0) +
        (if c < a ∧ a < b ∧ b < l then A a l * A b l * A a b * A a c * A b c else 0) +
        (if a < b ∧ b < c ∧ c < l then A a l * A b l * A c l * A a b * A a c else 0) +
        (if a < c ∧ c < b ∧ b < l then A a l * A b l * A a b * A a c * A b c else 0) +
        (if a < b ∧ b < c ∧ c < l then A a l * A b l * A a b * A a c * A b c else 0)) := by
    unfold Rd
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun l _ => ?_))
    by_cases hal : a < l
    · simp only [if_pos hal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at hal ⊢
      split_ifs <;> first | ring1 | (exfalso; omega)
    · simp only [if_neg hal]
      symm
      refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => ?_))
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at hal ⊢
      split_ifs <;> first | ring1 | (exfalso; omega)
  rw [hR]
  simp only [Finset.sum_add_distrib]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · rw [sw34, sw23]
  · rw [sw34, sw23]
  · rw [sw12, sw34, sw23, sw34]
  · rw [sw34, sw23]
  · rw [sw34, sw23, sw34]
  · rw [sw34, sw23]

def Dg (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ j, ∑ k, ∑ i, if j < k ∧ i < j then A j k ^ 2 * A i j ^ 2 else 0
def Qc (A : Fin n → Fin n → ℝ) (a l : Fin n) : ℝ :=
  ∑ j, ∑ i, if a < j ∧ j < l ∧ i < a then 2 * (A j l * (A i a * A i j)) else 0

lemma I4 (A : Fin n → Fin n → ℝ) :
    (∑ a, ∑ l, if a < l then Ltri A a l ^ 2 else 0) =
      Dg A + ∑ a, ∑ l, if a < l then A a l * Qc A a l else 0 := by

  have hL : (∑ a, ∑ l, if a < l then Ltri A a l ^ 2 else 0) =
      ∑ a, ∑ l, ∑ j, ∑ j', if a < l ∧ a < j ∧ j < l ∧ a < j' ∧ j' < l then
        A a j * A j l * (A a j' * A j' l) else 0 := by
    unfold Ltri
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [sq, Finset.sum_mul_sum]
    by_cases hal : a < l
    · simp only [if_pos hal]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j' _ => ?_))
      split_ifs <;> simp_all
    · simp only [if_neg hal]
      symm
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun j' _ => ?_))
      simp [hal]
  rw [hL]

  have hsplit : ∀ a l j j' : Fin n, (if a < l ∧ a < j ∧ j < l ∧ a < j' ∧ j' < l then
        A a j * A j l * (A a j' * A j' l) else 0) =
      (if j = j' then (if a < l ∧ a < j ∧ j < l then A j l ^ 2 * A a j ^ 2 else 0) else 0) +
      (if a < l ∧ a < j ∧ j < l ∧ j < j' ∧ j' < l then A a j * A j l * (A a j' * A j' l) else 0) +
      (if a < l ∧ a < j' ∧ j' < l ∧ j' < j ∧ j < l then A a j' * A j' l * (A a j * A j l) else 0) := by
    intro a l j j'
    by_cases hjj : j = j'
    · subst hjj
      simp only [if_true, lt_irrefl, and_false, false_and, if_false, add_zero]
      split_ifs <;> first | ring1 | (exfalso; tauto)
    · simp only [if_neg hjj, zero_add]
      simp only [Fin.lt_def, Fin.ext_iff] at hjj ⊢
      split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

  have hswap : (∑ a, ∑ l, ∑ j, ∑ j', if a < l ∧ a < j' ∧ j' < l ∧ j' < j ∧ j < l then
        A a j' * A j' l * (A a j * A j l) else 0) =
      ∑ a, ∑ l, ∑ j, ∑ j', if a < l ∧ a < j ∧ j < l ∧ j < j' ∧ j' < l then
        A a j * A j l * (A a j' * A j' l) else 0 := by
    rw [sw34]
  rw [hswap]
  have hD : (∑ a, ∑ l, ∑ j, if a < l ∧ a < j ∧ j < l then A j l ^ 2 * A a j ^ 2 else 0) = Dg A := by
    unfold Dg
    rw [tw12, tw23, tw12]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ =>
      Finset.sum_congr rfl (fun a _ => ?_)))
    simp only [Fin.lt_def]
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [hD]
  have hQ : (∑ a, ∑ l, if a < l then A a l * Qc A a l else 0) =
      ∑ a, ∑ l, ∑ j, ∑ i, if a < l ∧ a < j ∧ j < l ∧ i < a then 2 * (A i a * A a l * (A i j * A j l))
        else 0 := by
    unfold Qc
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun l _ => ?_))
    by_cases hal : a < l
    · simp only [if_pos hal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      split_ifs <;> first | ring1 | simp_all
    · simp only [if_neg hal]
      symm
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => ?_))
      simp [hal]
  rw [hQ, add_assoc, ← two_mul]
  congr 1
  simp only [Finset.mul_sum]
  conv_lhs => rw [sw23, sw12, sw23, sw34]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ =>
    Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun a _ => ?_))))
  simp only [Fin.lt_def]
  split_ifs <;> first | ring1 | (exfalso; omega)
end RBE

open Finset RGGThreshold

namespace RBE
variable {n : ℕ}

lemma cadj_abs_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n)) (u v : Fin n) :
    |centredAdj p H u v| ≤ 1 := by
  unfold centredAdj; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma cadj_sq_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n)) (u v : Fin n) :
    centredAdj p H u v ^ 2 ≤ |centredAdj p H u v| := by
  have h := cadj_abs_le p hp0 hp1 H u v
  rw [← sq_abs]; nlinarith [abs_nonneg (centredAdj p H u v)]

lemma sum_ite_interval (a l : Fin n) (hal : a < l) (f : Fin n → ℝ) :
    (∑ j, if a < j ∧ j < l then f j else 0) =
      (∑ j ∈ tailSet n (a.val + 1), f j) - ∑ j ∈ tailSet n l.val, f j := by
  unfold tailSet
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Fin.lt_def] at hal ⊢
  split_ifs <;> first | ring1 | (exfalso; omega)

lemma sum_ite_head (a : Fin n) (f : Fin n → ℝ) :
    (∑ i, if i < a then f i else 0) = (∑ i ∈ tailSet n 0, f i) - ∑ i ∈ tailSet n a.val, f i := by
  unfold tailSet
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Fin.lt_def]
  split_ifs <;> first | ring1 | (exfalso; omega)

lemma abs_sum_ite_le {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c] (f : ι → ℝ) :
    |∑ x, if c x then f x else 0| ≤ ∑ x, if c x then |f x| else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
  split_ifs <;> simp

variable (K : ℝ) (p : ℝ) (H : SimpleGraph (Fin n))

lemma pair_interval_bound (hE : InEw K n p H) (a l : Fin n) (hal : a < l) (s₂ : Fin n)
    (hs : a ≠ s₂) :
    |∑ j, if a < j ∧ j < l then centredAdj p H a j * centredAdj p H s₂ j else 0| ≤
      2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) := by
  rw [sum_ite_interval a l hal]
  have h1 := hE.2.2.2.1 (a.val + 1) (by have := l.isLt; simp only [Fin.lt_def] at hal; omega) a s₂ hs
  have h2 := hE.2.2.2.1 l.val l.isLt a s₂ hs
  calc _ ≤ |∑ j ∈ tailSet n (a.val + 1), centredAdj p H a j * centredAdj p H s₂ j| +
        |∑ j ∈ tailSet n l.val, centredAdj p H a j * centredAdj p H s₂ j| := abs_sub _ _
    _ ≤ _ := by linarith

lemma pair_head_bound (hE : InEw K n p H) (a s₂ : Fin n) (hs : a ≠ s₂) :
    |∑ i, if i < a then centredAdj p H a i * centredAdj p H s₂ i else 0| ≤
      2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) := by
  rw [sum_ite_head a]
  have h1 := hE.2.2.2.1 0 (by have := a.isLt; omega) a s₂ hs
  have h2 := hE.2.2.2.1 a.val a.isLt a s₂ hs
  calc _ ≤ |∑ j ∈ tailSet n 0, centredAdj p H a j * centredAdj p H s₂ j| +
        |∑ j ∈ tailSet n a.val, centredAdj p H a j * centredAdj p H s₂ j| := abs_sub _ _
    _ ≤ _ := by linarith

lemma Ltri_bound (hE : InEw K n p H) (a l : Fin n) (hal : a < l) :
    |Ltri (centredAdj p H) a l| ≤ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) := by
  unfold Ltri
  have e : (∑ j, if a < j ∧ j < l then centredAdj p H a j * centredAdj p H j l else 0) =
      ∑ j, if a < j ∧ j < l then centredAdj p H a j * centredAdj p H l j else 0 :=
    Finset.sum_congr rfl (fun j _ => by rw [cadj_symm p H j l])
  rw [e]
  exact pair_interval_bound K p H hE a l hal l (ne_of_lt hal)

lemma Qc_bound (hK : 0 ≤ K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hE : InEw K n p H) (a l : Fin n) :
    |Qc (centredAdj p H) a l| ≤
      2 * (K * p * n) * (2 * (K * Real.sqrt (p ^ 2 * n * Real.log n))) := by
  set b := 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) with hb
  have hQ : Qc (centredAdj p H) a l = ∑ j, if a < j ∧ j < l then 2 * centredAdj p H l j *
      (∑ i, if i < a then centredAdj p H a i * centredAdj p H j i else 0) else 0 := by
    unfold Qc
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i < a
      · rw [if_pos ⟨h.1, h.2, hi⟩, if_pos hi, cadj_symm p H j l, cadj_symm p H i a,
          cadj_symm p H i j]; ring
      · rw [if_neg (fun h' => hi h'.2.2), if_neg hi]; ring
    · refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  rw [hQ]
  refine (abs_sum_ite_le _ _).trans ?_
  calc _ ≤ ∑ j, 2 * |centredAdj p H l j| * b := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        split_ifs with h
        · rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left (pair_head_bound K p H hE a j (ne_of_lt h.1))
            (by positivity)
        · have : 0 ≤ b := by rw [hb]; positivity
          positivity
    _ = 2 * b * ∑ j, |centredAdj p H l j| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ 2 * b * (K * p * n) := by
        apply mul_le_mul_of_nonneg_left (hE.1 l)
        have : 0 ≤ b := by rw [hb]; positivity
        positivity
    _ = _ := by ring

lemma dsum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (cond : ι → Prop) [DecidablePred cond]
    (g : ι → ℝ) (h : ι → κ → ℝ) (hg : ∀ b, 0 ≤ g b) (X Y : ℝ) (hX : ∑ b, g b ≤ X)
    (hY : ∀ b, cond b → ∑ c, h b c ≤ Y) (hY0 : 0 ≤ Y) :
    ∑ b, ∑ c, (if cond b then g b * h b c else 0) ≤ X * Y := by
  calc _ = ∑ b, (if cond b then g b * ∑ c, h b c else 0) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs <;> simp [Finset.mul_sum]
    _ ≤ ∑ b, g b * Y := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        split_ifs with hb
        · exact mul_le_mul_of_nonneg_left (hY b hb) (hg b)
        · exact mul_nonneg (hg b) hY0
    _ = (∑ b, g b) * Y := by rw [Finset.sum_mul]
    _ ≤ X * Y := mul_le_mul_of_nonneg_right hX hY0

lemma sum_ite_abs_le {ι : Type*} [Fintype ι] (c : ι → Prop) [DecidablePred c] (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (∑ x, if c x then f x else 0) ≤ ∑ x, f x :=
  Finset.sum_le_sum (fun x _ => by split_ifs <;> simp [hf x])

lemma Dg_bound (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hE : InEw K n p H) :
    Dg (centredAdj p H) ≤ n * (K * p * n) ^ 2 := by
  unfold Dg
  calc _ ≤ ∑ j, ∑ k, ∑ i, |centredAdj p H j k| * |centredAdj p H j i| := by
        refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
          Finset.sum_le_sum (fun i _ => ?_)))
        split_ifs
        · rw [cadj_symm p H i j]
          exact mul_le_mul (cadj_sq_le p hp0 hp1 H j k) (cadj_sq_le p hp0 hp1 H j i) (sq_nonneg _)
            (abs_nonneg _)
        · positivity
    _ = ∑ j, (∑ k, |centredAdj p H j k|) * (∑ i, |centredAdj p H j i|) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul_sum]
    _ ≤ ∑ _j : Fin n, (K * p * n) * (K * p * n) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul (hE.1 j) (hE.1 j) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
          ((Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (hE.1 j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma R4_bound (hE : InEw K n p H) (a l : Fin n) (hal : a < l) :
    |R4 (centredAdj p H) a l| ≤ (K * p * n) * (K * p ^ 2 * n) := by
  unfold R4
  have hκ : 0 ≤ K * p ^ 2 * n := (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (abs_nonneg (centredAdj p H a i)) (abs_nonneg (centredAdj p H l i)))).trans
    (hE.2.1 a l (ne_of_lt hal))
  calc _ ≤ ∑ b, ∑ c, |if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then
        centredAdj p H b l * (centredAdj p H a c * centredAdj p H b c) else 0| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, ∑ c, (if a < b then |centredAdj p H l b| *
          (|centredAdj p H a c| * |centredAdj p H b c|) else 0) := by
        refine Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => ?_))
        split_ifs with h1 h2
        · rw [abs_mul, abs_mul, cadj_symm p H b l]
        · exact absurd h1.1 h2
        · simp; positivity
        · simp
    _ ≤ _ := dsum_le _ _ _ (fun b => abs_nonneg _) _ _ (hE.1 l)
          (fun b hb => hE.2.1 a b (ne_of_lt hb)) hκ

lemma Rd_bound (hE : InEw K n p H) (a l : Fin n) (hal : a < l) :
    |Rd (centredAdj p H) a l| ≤ 4 * (K * p ^ 2 * n) ^ 2 := by
  unfold Rd
  set κ := K * p ^ 2 * n with hκdef
  have hκ : 0 ≤ κ := (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (abs_nonneg (centredAdj p H a i)) (abs_nonneg (centredAdj p H l i)))).trans
    (hE.2.1 a l (ne_of_lt hal))
  have hla : ∑ b, |centredAdj p H l b| * |centredAdj p H a b| ≤ κ :=
    hE.2.1 l a (ne_of_gt hal)
  set T1 : Fin n → Fin n → ℝ := fun b c => if a < b ∧ b < l then
    (|centredAdj p H l b| * |centredAdj p H a b|) * (|centredAdj p H a c| * |centredAdj p H b c|)
    else 0 with hT1
  set T2a : Fin n → Fin n → ℝ := fun b c => if a < b ∧ b < l then
    (|centredAdj p H l b| * |centredAdj p H a b|) *
      (if c < l then |centredAdj p H l c| * |centredAdj p H a c| else 0) else 0 with hT2a
  set T2b : Fin n → Fin n → ℝ := fun b c => if a < b ∧ b < l then
    (|centredAdj p H l b| * |centredAdj p H a b|) *
      (if c < l then |centredAdj p H l c| * |centredAdj p H b c| else 0) else 0 with hT2b
  set T2c : Fin n → Fin n → ℝ := fun c b => if c < l then
    (|centredAdj p H l c| * |centredAdj p H a c|) *
      (if a < b ∧ b < l then |centredAdj p H l b| * |centredAdj p H c b| else 0) else 0 with hT2c
  have hpt : ∀ b c, |(if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then centredAdj p H b l *
      (centredAdj p H a b * centredAdj p H a c * centredAdj p H b c) else 0) +
      (if a < b ∧ b < c ∧ c < l then centredAdj p H b l * (centredAdj p H c l *
        (centredAdj p H a b * centredAdj p H a c + centredAdj p H a b * centredAdj p H b c +
          centredAdj p H a c * centredAdj p H b c)) else 0)| ≤
      T1 b c + T2a b c + T2b b c + T2c c b := by
    intro b c
    have n1 : 0 ≤ T2a b c := by simp only [hT2a]; split_ifs <;> positivity
    have n2 : 0 ≤ T2b b c := by simp only [hT2b]; split_ifs <;> positivity
    have n3 : 0 ≤ T2c c b := by simp only [hT2c]; split_ifs <;> positivity
    have n0 : 0 ≤ T1 b c := by simp only [hT1]; split_ifs <;> positivity
    refine (abs_add_le _ _).trans ?_
    have e1 : |(if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then centredAdj p H b l *
      (centredAdj p H a b * centredAdj p H a c * centredAdj p H b c) else 0)| ≤ T1 b c := by
      simp only [hT1]
      split_ifs with h1 h2
      · rw [cadj_symm p H b l]; simp only [abs_mul]; ring_nf; exact le_refl _
      · exact absurd ⟨h1.1, h1.2.1⟩ h2
      · simp; positivity
      · simp
    have e2 : |(if a < b ∧ b < c ∧ c < l then centredAdj p H b l * (centredAdj p H c l *
        (centredAdj p H a b * centredAdj p H a c + centredAdj p H a b * centredAdj p H b c +
          centredAdj p H a c * centredAdj p H b c)) else 0)| ≤ T2a b c + T2b b c + T2c c b := by
      split_ifs with h
      · have hbl : b < l := h.2.1.trans h.2.2
        simp only [hT2a, hT2b, hT2c, if_pos (⟨h.1, hbl⟩ : a < b ∧ b < l), if_pos h.2.2]
        rw [cadj_symm p H b l, cadj_symm p H c l, cadj_symm p H b c]
        refine (abs_mul _ _).le.trans ?_
        rw [abs_mul]
        have := abs_add_three (centredAdj p H a b * centredAdj p H a c)
          (centredAdj p H a b * centredAdj p H c b) (centredAdj p H a c * centredAdj p H c b)
        simp only [abs_mul] at this ⊢
        have h0 : 0 ≤ |centredAdj p H l b| * |centredAdj p H l c| := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h0]
      · simp; positivity
    linarith
  calc _ ≤ ∑ b, ∑ c, |(if a < b ∧ b < l ∧ c < l ∧ c ≠ a ∧ c ≠ b then centredAdj p H b l *
      (centredAdj p H a b * centredAdj p H a c * centredAdj p H b c) else 0) +
      (if a < b ∧ b < c ∧ c < l then centredAdj p H b l * (centredAdj p H c l *
        (centredAdj p H a b * centredAdj p H a c + centredAdj p H a b * centredAdj p H b c +
          centredAdj p H a c * centredAdj p H b c)) else 0)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, ∑ c, (T1 b c + T2a b c + T2b b c + T2c c b) :=
        Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => hpt b c))
    _ = (∑ b, ∑ c, T1 b c) + (∑ b, ∑ c, T2a b c) + (∑ b, ∑ c, T2b b c) +
          ∑ c, ∑ b, T2c c b := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ κ * κ + κ * κ + κ * κ + κ * κ := by
        gcongr
        · exact dsum_le _ _ _ (fun b => by positivity) _ _ hla
            (fun b hb => hE.2.1 a b (ne_of_lt hb.1)) hκ
        · exact dsum_le _ _ _ (fun b => by positivity) _ _ hla
            (fun b hb => (sum_ite_abs_le _ _ (fun c => by positivity)).trans (hE.2.1 l a (ne_of_gt hal))) hκ
        · exact dsum_le _ _ _ (fun b => by positivity) _ _ hla
            (fun b hb => (sum_ite_abs_le _ _ (fun c => by positivity)).trans
              (hE.2.1 l b (ne_of_gt hb.2))) hκ
        · refine dsum_le _ _ _ (fun c => by positivity) _ _ hla ?_ hκ
          · intro c hc
            exact (sum_ite_abs_le _ _ (fun b => by positivity)).trans (hE.2.1 l c (ne_of_gt hc))
    _ = _ := by ring

end RBE

open Finset RGGThreshold

namespace RBE
variable {n : ℕ}

lemma sum_pr (g : Fin n → Fin n → ℝ) :
    ∑ q : Pr n, g q.1.1 q.1.2 = ∑ a, ∑ l, if a < l then g a l else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v : Fin n × Fin n => v.1 < v.2))
    (fun v => by simp) (fun v => g v.1 v.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

lemma card_pr_le : (Fintype.card (Pr n) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := Fintype.card_subtype_le (fun q : Fin n × Fin n => q.1 < q.2)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have : ((Fintype.card (Pr n) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
  rw [sq]; push_cast at this; exact this

lemma sum_pr_le (f : Pr n → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hf : ∀ q, f q ≤ B) :
    ∑ q, f q ≤ (n : ℝ) ^ 2 * B := by
  calc _ ≤ ∑ _q : Pr n, B := Finset.sum_le_sum (fun q _ => hf q)
    _ = (Fintype.card (Pr n) : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right card_pr_le hB0

lemma ent (p : ℝ) (x y : Pr n → Bool) (q : Pr n) (hxy : ∀ b, rk b < rk q → x b = y b)
    (u v : Fin n)
    (h : (u.val < v.val ∨ v.val < u.val) ∧ ((u.val < q.1.2.val ∧ v.val < q.1.2.val) ∨
      (u.val = q.1.2.val ∧ q.1.1.val < v.val ∧ v.val < q.1.2.val) ∨
      (v.val = q.1.2.val ∧ q.1.1.val < u.val ∧ u.val < q.1.2.val))) :
    centredAdj p (gx x) u v = centredAdj p (gx y) u v := by
  rcases h.1 with huv | hvu
  · exact cadj_congr p x y q hxy u v huv (by
      rcases h.2 with h2 | h2 | h2
      · left; exact h2.2
      · omega
      · right; exact ⟨Fin.ext h2.1, h2.2.1⟩)
  · rw [cadj_symm p (gx x) u v, cadj_symm p (gx y) u v]
    exact cadj_congr p x y q hxy v u hvu (by
      rcases h.2 with h2 | h2 | h2
      · left; exact h2.1
      · right; exact ⟨Fin.ext h2.1, h2.2.1⟩
      · omega)

lemma Ltri_congr (p : ℝ) (x y : Pr n → Bool) (q : Pr n) (hxy : ∀ b, rk b < rk q → x b = y b) :
    Ltri (centredAdj p (gx x)) q.1.1 q.1.2 = Ltri (centredAdj p (gx y)) q.1.1 q.1.2 := by
  unfold Ltri
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · simp only [Fin.lt_def] at h
    rw [ent p x y q hxy q.1.1 j (by omega), ent p x y q hxy j q.1.2 (by omega)]
  · rfl

lemma R4_congr (p : ℝ) (x y : Pr n → Bool) (q : Pr n) (hxy : ∀ b, rk b < rk q → x b = y b) :
    R4 (centredAdj p (gx x)) q.1.1 q.1.2 = R4 (centredAdj p (gx y)) q.1.1 q.1.2 := by
  unfold R4
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  split_ifs with h
  · simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h
    rw [ent p x y q hxy b q.1.2 (by omega), ent p x y q hxy q.1.1 c (by omega),
      ent p x y q hxy b c (by omega)]
  · rfl

lemma Rd_congr (p : ℝ) (x y : Pr n → Bool) (q : Pr n) (hxy : ∀ b, rk b < rk q → x b = y b) :
    Rd (centredAdj p (gx x)) q.1.1 q.1.2 = Rd (centredAdj p (gx y)) q.1.1 q.1.2 := by
  unfold Rd
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  congr 1
  · split_ifs with h
    · simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h
      rw [ent p x y q hxy b q.1.2 (by omega), ent p x y q hxy q.1.1 b (by omega),
        ent p x y q hxy q.1.1 c (by omega), ent p x y q hxy b c (by omega)]
    · rfl
  · split_ifs with h
    · simp only [Fin.lt_def] at h
      rw [ent p x y q hxy b q.1.2 (by omega), ent p x y q hxy c q.1.2 (by omega),
        ent p x y q hxy q.1.1 b (by omega), ent p x y q hxy q.1.1 c (by omega),
        ent p x y q hxy b c (by omega)]
    · rfl

lemma Qc_congr (p : ℝ) (x y : Pr n → Bool) (q : Pr n) (hxy : ∀ b, rk b < rk q → x b = y b) :
    Qc (centredAdj p (gx x)) q.1.1 q.1.2 = Qc (centredAdj p (gx y)) q.1.1 q.1.2 := by
  unfold Qc
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  split_ifs with h
  · simp only [Fin.lt_def] at h
    rw [ent p x y q hxy j q.1.2 (by omega), ent p x y q hxy i q.1.1 (by omega),
      ent p x y q hxy i j (by omega)]
  · rfl

lemma expose (p : ℝ) (x : Pr n → Bool) (g : Fin n → Fin n → ℝ) :
    (∑ a, ∑ l, if a < l then centredAdj p (gx x) a l * g a l else 0) =
      ∑ q : Pr n, g q.1.1 q.1.2 * xiB p (x q) := by
  rw [← sum_pr (fun a l => centredAdj p (gx x) a l * g a l)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [cadj_gx_pr, mul_comm]

end RBE

open Finset RGGThreshold

namespace RBE
variable {n : ℕ}

lemma sumW_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ x : α → Bool, ∏ a, wB p (x a) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => wB p b)]
  simp [wB]

lemma sum_pr_le' (f : Pr n → ℝ) (B : ℝ) (hn : 0 < (n : ℝ)) (hB : 0 ≤ B)
    (hf : ∀ q, (n : ℝ) ^ 2 * f q ≤ B) : ∑ q, f q ≤ B := by
  have h := sum_pr_le f (B / (n : ℝ) ^ 2) (by positivity) (fun q => by
    rw [le_div_iff₀ (by positivity)]; linarith [hf q, mul_comm ((n : ℝ) ^ 2) (f q)])
  calc _ ≤ _ := h
    _ = B := by field_simp

lemma three_sq (p u v w : ℝ) (hp : 0 ≤ p) :
    4 * p * (u + v + w) ^ 2 ≤ 12 * p * u ^ 2 + 12 * p * v ^ 2 + 12 * p * w ^ 2 := by
  nlinarith [mul_nonneg hp (add_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (v - w)))
    (sq_nonneg (u - w)))]

lemma sqrt_le_one_add (z : ℝ) (hz : 0 ≤ z) : Real.sqrt z ≤ 1 + z := by
  have h := Real.sq_sqrt hz
  nlinarith [Real.sqrt_nonneg z, sq_nonneg (Real.sqrt z - 1)]

lemma basic_facts (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) (hn : ⌈1 / η ^ 2⌉₊ + 2 ≤ n) (p : ℝ)
    (hpl : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p) :
    1 ≤ (n : ℝ) ∧ 0 < p ∧ 1 ≤ (n : ℝ) * p ∧ 0 ≤ Real.log n ∧ Real.log n ≤ 2 * η * n ∧
      1 ≤ η * n := by
  have hc : (⌈1 / η ^ 2⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hc1 : 1 / η ^ 2 ≤ (n : ℝ) := by linarith [Nat.le_ceil (1 / η ^ 2)]
  have hn1 : 1 ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / η ^ 2⌉₊]
  have hn0 : 0 < (n : ℝ) := by linarith
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h1s : 1 / η ≤ s := by
    have := Real.sqrt_le_sqrt hc1
    rwa [show 1 / η ^ 2 = (1 / η) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hηs : 1 ≤ η * s := by rw [div_le_iff₀ hη] at h1s; linarith
  have hge : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hs1 : 1 ≤ s := le_trans hge h1s
  have hsn : s ≤ η * n := by rw [← hs2]; nlinarith
  refine ⟨hn1, ?_, ?_, Real.log_nonneg hn1, ?_, by linarith⟩
  · exact lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hpl
  · have h := Real.rpow_le_rpow_of_exponent_le hn1 (show (-1 : ℝ) ≤ -(1 / 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    have := mul_le_mul_of_nonneg_left (h.trans hpl) hn0.le
    rwa [mul_inv_cancel₀ hn0.ne'] at this
  · have h := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    have : Real.sqrt n / (1 / 2) = 2 * s := by rw [hs]; ring
    linarith

lemma theta_facts (n p θ₁ θ₂ θ₃ : ℝ) (hnp : 1 ≤ n * p) (h1 : |θ₁| ≤ 1 / (n * p) ^ (3 / 2 : ℝ))
    (h2 : |θ₂| ≤ 1 / (n * p) ^ 3) (h3 : |θ₃| ≤ 1 / (n * p) ^ 3) :
    θ₁ ^ 2 * (n * p) ^ 3 ≤ 1 ∧ |θ₂| * (n * p) ^ 3 ≤ 1 ∧ |θ₃| * (n * p) ^ 3 ≤ 1 := by
  have ht0 : 0 < n * p := by linarith
  refine ⟨?_, (le_div_iff₀ (by positivity)).mp h2, (le_div_iff₀ (by positivity)).mp h3⟩
  have e : (n * p) ^ (3 / 2 : ℝ) = (n * p) * Real.sqrt (n * p) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [e] at h1
  have hq : |θ₁| * ((n * p) * Real.sqrt (n * p)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
  have h0 : 0 ≤ |θ₁| * ((n * p) * Real.sqrt (n * p)) := by positivity
  have hsq := Real.sq_sqrt ht0.le
  have : (|θ₁| * ((n * p) * Real.sqrt (n * p))) ^ 2 = θ₁ ^ 2 * (n * p) ^ 3 := by
    rw [mul_pow, mul_pow, hsq, sq_abs]; ring
  nlinarith [mul_le_mul hq hq h0 zero_le_one]

lemma nb_X (n p θ₁ θ₂ θ₃ : ℝ) (hnp : 1 ≤ n * p)
    (ht1 : θ₁ ^ 2 * (n * p) ^ 3 ≤ 1) (ht2 : |θ₂| * (n * p) ^ 3 ≤ 1)
    (ht3 : |θ₃| * (n * p) ^ 3 ≤ 1) :
    θ₁ ^ 2 * p ^ 2 * n ^ 2 ≤ 1 ∧ θ₁ ^ 4 * p ^ 6 * n ^ 6 ≤ 1 ∧ θ₂ ^ 2 * p ^ 6 * n ^ 6 ≤ 1 ∧
      θ₃ ^ 2 * p ^ 6 * n ^ 6 ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ θ₁ ^ 2 * (n * p) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hnp h0
    have e1 : θ₁ ^ 2 * (n * p) ^ 2 * (n * p) = θ₁ ^ 2 * (n * p) ^ 3 := by ring
    have e2 : θ₁ ^ 2 * p ^ 2 * n ^ 2 = θ₁ ^ 2 * (n * p) ^ 2 * 1 := by ring
    linarith
  · have h0 : 0 ≤ θ₁ ^ 2 * (n * p) ^ 3 := by positivity
    have h := mul_le_mul ht1 ht1 h0 zero_le_one
    have e : θ₁ ^ 2 * (n * p) ^ 3 * (θ₁ ^ 2 * (n * p) ^ 3) = θ₁ ^ 4 * p ^ 6 * n ^ 6 := by ring
    linarith
  · have h0 : 0 ≤ |θ₂| * (n * p) ^ 3 := by positivity
    have h := mul_le_mul ht2 ht2 h0 zero_le_one
    have e : (|θ₂| * (n * p) ^ 3) * (|θ₂| * (n * p) ^ 3) = θ₂ ^ 2 * p ^ 6 * n ^ 6 := by
      rw [← sq_abs θ₂]; ring
    linarith
  · have h0 : 0 ≤ |θ₃| * (n * p) ^ 3 := by positivity
    have h := mul_le_mul ht3 ht3 h0 zero_le_one
    have e : (|θ₃| * (n * p) ^ 3) * (|θ₃| * (n * p) ^ 3) = θ₃ ^ 2 * p ^ 6 * n ^ 6 := by
      rw [← sq_abs θ₃]; ring
    linarith

lemma sq_le_quarter {x : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 ≤ 1 / 16) : x ≤ 1 / 4 := by nlinarith

lemma sq_le_half {x : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 ≤ 1 / 4) : x ≤ 1 / 2 := by nlinarith

lemma nb_tri (K p n θ₁ η L b : ℝ) (hn0 : 0 < n) (hL0 : 0 ≤ L) (hL : L ≤ 2 * η * n)
    (hX1 : θ₁ ^ 2 * p ^ 2 * n ^ 2 ≤ 1) (hb0 : 0 ≤ b) (hb2 : b ^ 2 = 4 * K ^ 2 * (p ^ 2 * n * L))
    (hηs1 : 200 * K ^ 2 * η ≤ 1) (hK2η : 0 ≤ K ^ 2 * η) : |θ₁| * b ≤ 1 / 4 := by
  have hA : θ₁ ^ 2 * (p ^ 2 * n * L) * n ≤ 2 * η * n := by
    have e : θ₁ ^ 2 * (p ^ 2 * n * L) * n = (θ₁ ^ 2 * p ^ 2 * n ^ 2) * L := by ring
    have h := mul_le_mul_of_nonneg_right hX1 hL0
    linarith
  have hB : θ₁ ^ 2 * (p ^ 2 * n * L) ≤ 2 * η := le_of_mul_le_mul_right hA hn0
  have hsq : (|θ₁| * b) ^ 2 ≤ 1 / 16 := by
    have e : (|θ₁| * b) ^ 2 = 4 * K ^ 2 * (θ₁ ^ 2 * (p ^ 2 * n * L)) := by
      rw [mul_pow, sq_abs, hb2]; ring
    have h := mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 4 * K ^ 2)
    linarith
  exact sq_le_quarter (mul_nonneg (abs_nonneg θ₁) hb0) hsq

lemma nb_R4 (K p n θ₂ η R : ℝ) (hn0 : 0 < n) (hR : |R| ≤ (K * p * n) * (K * p ^ 2 * n))
    (ht2 : |θ₂| * (n * p) ^ 3 ≤ 1) (hη1 : 1 ≤ η * n) (hηs1 : 200 * K ^ 2 * η ≤ 1)
    (hK2η : 0 ≤ K ^ 2 * η) : |θ₂ * R| ≤ 1 / 8 := by
  rw [abs_mul]
  have h1 : |θ₂| * ((K * p * n) * (K * p ^ 2 * n)) * n ≤ K ^ 2 * η * n := by
    have e : |θ₂| * ((K * p * n) * (K * p ^ 2 * n)) * n = K ^ 2 * (|θ₂| * (n * p) ^ 3) := by ring
    have q1 := mul_le_mul_of_nonneg_left (ht2.trans hη1) (sq_nonneg K)
    have e2 : K ^ 2 * (η * n) = K ^ 2 * η * n := by ring
    linarith
  have h2 := le_of_mul_le_mul_right h1 hn0
  have h3 := mul_le_mul_of_nonneg_left hR (abs_nonneg θ₂)
  linarith

lemma nb_Rd (K p n θ₃ η R : ℝ) (hn0 : 0 < n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hR : |R| ≤ 4 * (K * p ^ 2 * n) ^ 2)
    (ht3 : |θ₃| * (n * p) ^ 3 ≤ 1) (hη1 : 1 ≤ η * n) (hηs1 : 200 * K ^ 2 * η ≤ 1)
    (hK2η : 0 ≤ K ^ 2 * η) : |θ₃ * R| ≤ 1 / 8 := by
  rw [abs_mul]
  have h1 : |θ₃| * (4 * (K * p ^ 2 * n) ^ 2) * n ≤ 4 * K ^ 2 * η * n := by
    have e : |θ₃| * (4 * (K * p ^ 2 * n) ^ 2) * n = 4 * K ^ 2 * p * (|θ₃| * (n * p) ^ 3) := by
      ring
    have q1 := mul_le_mul_of_nonneg_left ht3 (by positivity : (0:ℝ) ≤ 4 * K ^ 2 * p)
    have q2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0:ℝ) ≤ 4 * K ^ 2)
    have q3 := mul_le_mul_of_nonneg_left hη1 (by positivity : (0:ℝ) ≤ 4 * K ^ 2)
    have e2 : 4 * K ^ 2 * (η * n) = 4 * K ^ 2 * η * n := by ring
    linarith
  have h2 := le_of_mul_le_mul_right h1 hn0
  have h3 := mul_le_mul_of_nonneg_left hR (abs_nonneg θ₃)
  linarith

lemma nb_Q (K p n θ₁ η L b Q : ℝ) (hK : 0 ≤ K) (hn1 : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL0 : 0 ≤ L) (hL : L ≤ 2 * η * n) (hX1' : θ₁ ^ 4 * p ^ 6 * n ^ 6 ≤ 1) (hb0 : 0 ≤ b)
    (hb2 : b ^ 2 = 4 * K ^ 2 * (p ^ 2 * n * L)) (hηs2 : 20000 * K ^ 4 * η ≤ 1)
    (hK4η : 0 ≤ K ^ 4 * η) (hQ : |Q| ≤ 2 * (K * p * n) * b) :
    |12 * p * θ₁ ^ 2 * Q| ≤ 1 / 2 ∧ n ^ 2 * (4 * p * (12 * p * θ₁ ^ 2 * Q) ^ 2) ≤ 1 := by
  have hn0 : 0 < n := by linarith
  set Z := 12 * p * θ₁ ^ 2 * (2 * (K * p * n) * b) with hZ
  have hμ0 : 0 ≤ 12 * p * θ₁ ^ 2 := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hZn : Z ^ 2 * n ^ 2 ≤ 4608 * K ^ 4 * η := by
    have e : Z ^ 2 * n ^ 2 * n = 2304 * K ^ 4 * (θ₁ ^ 4 * p ^ 6 * n ^ 6) * L := by
      have : Z ^ 2 = (12 * p * θ₁ ^ 2 * (2 * (K * p * n))) ^ 2 * b ^ 2 := by rw [hZ]; ring
      rw [this, hb2]; ring
    have q1 := mul_le_mul_of_nonneg_right hX1' (by positivity : (0:ℝ) ≤ 2304 * K ^ 4 * L)
    have q2 := mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ 2304 * K ^ 4)
    have h : Z ^ 2 * n ^ 2 * n ≤ 4608 * K ^ 4 * η * n := by
      have e2 : 2304 * K ^ 4 * (2 * η * n) = 4608 * K ^ 4 * η * n := by ring
      have e3 : θ₁ ^ 4 * p ^ 6 * n ^ 6 * (2304 * K ^ 4 * L) =
          2304 * K ^ 4 * (θ₁ ^ 4 * p ^ 6 * n ^ 6) * L := by ring
      linarith
    exact le_of_mul_le_mul_right h hn0
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hZ1 : Z ^ 2 ≤ 4608 * K ^ 4 * η := by
    have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg Z)
    linarith
  have hZ2 : Z ≤ 1 / 2 := sq_le_half hZ0 (by linarith)
  have hQ' : |12 * p * θ₁ ^ 2 * Q| ≤ Z := by
    rw [abs_mul, abs_of_nonneg hμ0, hZ]
    exact mul_le_mul_of_nonneg_left hQ hμ0
  refine ⟨hQ'.trans hZ2, ?_⟩
  have hs : (12 * p * θ₁ ^ 2 * Q) ^ 2 ≤ Z ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQ' 2
  have h0 : 0 ≤ (12 * p * θ₁ ^ 2 * Q) ^ 2 := sq_nonneg _
  have q1 : 4 * p * (12 * p * θ₁ ^ 2 * Q) ^ 2 ≤ 4 * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_right hp1 h0
    linarith
  have q2 := mul_le_mul_of_nonneg_left q1 (by positivity : (0:ℝ) ≤ n ^ 2)
  have e : n ^ 2 * (4 * Z ^ 2) = 4 * (Z ^ 2 * n ^ 2) := by ring
  linarith

lemma nb_Dg (K p n θ₁ D : ℝ) (hp0 : 0 ≤ p) (hD : D ≤ n * (K * p * n) ^ 2)
    (ht1 : θ₁ ^ 2 * (n * p) ^ 3 ≤ 1) : 12 * p * θ₁ ^ 2 * D ≤ 12 * K ^ 2 := by
  have q1 := mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ 12 * p * θ₁ ^ 2)
  have e : 12 * p * θ₁ ^ 2 * (n * (K * p * n) ^ 2) = 12 * K ^ 2 * (θ₁ ^ 2 * (n * p) ^ 3) := by
    ring
  have q2 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0:ℝ) ≤ 12 * K ^ 2)
  linarith

lemma nb_R4sq (K p n θ₂ R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hR : |R| ≤ (K * p * n) * (K * p ^ 2 * n)) (hX2 : θ₂ ^ 2 * p ^ 6 * n ^ 6 ≤ 1) :
    n ^ 2 * (12 * p * θ₂ ^ 2 * R ^ 2) ≤ 12 * K ^ 4 := by
  have hs : R ^ 2 ≤ ((K * p * n) * (K * p ^ 2 * n)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have q1 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ n ^ 2 * (12 * p * θ₂ ^ 2))
  have e : n ^ 2 * (12 * p * θ₂ ^ 2) * ((K * p * n) * (K * p ^ 2 * n)) ^ 2 =
      12 * K ^ 4 * p * (θ₂ ^ 2 * p ^ 6 * n ^ 6) := by ring
  have e2 : n ^ 2 * (12 * p * θ₂ ^ 2 * R ^ 2) = n ^ 2 * (12 * p * θ₂ ^ 2) * R ^ 2 := by ring
  have q2 := mul_le_mul_of_nonneg_left hX2 (by positivity : (0:ℝ) ≤ 12 * K ^ 4 * p)
  have q3 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0:ℝ) ≤ 12 * K ^ 4)
  linarith

lemma nb_Rdsq (K p n θ₃ R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hR : |R| ≤ 4 * (K * p ^ 2 * n) ^ 2) (hX3 : θ₃ ^ 2 * p ^ 6 * n ^ 6 ≤ 1) :
    n ^ 2 * (12 * p * θ₃ ^ 2 * R ^ 2) ≤ 192 * K ^ 4 := by
  have hs : R ^ 2 ≤ (4 * (K * p ^ 2 * n) ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have q1 := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ n ^ 2 * (12 * p * θ₃ ^ 2))
  have e : n ^ 2 * (12 * p * θ₃ ^ 2) * (4 * (K * p ^ 2 * n) ^ 2) ^ 2 =
      192 * K ^ 4 * p ^ 3 * (θ₃ ^ 2 * p ^ 6 * n ^ 6) := by ring
  have e2 : n ^ 2 * (12 * p * θ₃ ^ 2 * R ^ 2) = n ^ 2 * (12 * p * θ₃ ^ 2) * R ^ 2 := by ring
  have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0 hp1
  have q2 := mul_le_mul_of_nonneg_left hX3 (by positivity : (0:ℝ) ≤ 192 * K ^ 4 * p ^ 3)
  have q3 := mul_le_mul_of_nonneg_left hp3 (by positivity : (0:ℝ) ≤ 192 * K ^ 4)
  linarith

lemma onE_bounds (K p θ₁ θ₂ θ₃ η : ℝ) (H : SimpleGraph (Fin n)) (hK : 0 < K) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hE : InEw K n p H) (hn1 : 1 ≤ (n : ℝ)) (hnp : 1 ≤ n * p)
    (hL0 : 0 ≤ Real.log n) (hL : Real.log n ≤ 2 * η * n) (hη : 0 < η)
    (hηK : (20000 * K ^ 4 + 200 * K ^ 2 + 1) * η = 1) (hη1 : 1 ≤ η * n)
    (ht1 : θ₁ ^ 2 * (n * p) ^ 3 ≤ 1) (ht2 : |θ₂| * (n * p) ^ 3 ≤ 1)
    (ht3 : |θ₃| * (n * p) ^ 3 ≤ 1) :
    (∀ a l : Fin n, a < l → |θ₁ * Ltri (centredAdj p H) a l + θ₂ * R4 (centredAdj p H) a l +
        θ₃ * Rd (centredAdj p H) a l| ≤ 1 / 2) ∧
    (∀ a l : Fin n, |12 * p * θ₁ ^ 2 * Qc (centredAdj p H) a l| ≤ 1 / 2) ∧
    (∀ a l : Fin n, (n : ℝ) ^ 2 * (4 * p * (12 * p * θ₁ ^ 2 * Qc (centredAdj p H) a l) ^ 2) ≤ 1) ∧
    12 * p * θ₁ ^ 2 * Dg (centredAdj p H) ≤ 12 * K ^ 2 ∧
    (∀ a l : Fin n, a < l →
      (n : ℝ) ^ 2 * (12 * p * θ₂ ^ 2 * R4 (centredAdj p H) a l ^ 2) ≤ 12 * K ^ 4) ∧
    (∀ a l : Fin n, a < l →
      (n : ℝ) ^ 2 * (12 * p * θ₃ ^ 2 * Rd (centredAdj p H) a l ^ 2) ≤ 192 * K ^ 4) := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hK2η : 0 ≤ K ^ 2 * η := mul_nonneg hK2 hη.le
  have hK4η : 0 ≤ K ^ 4 * η := mul_nonneg hK4 hη.le
  have hηs1 : 200 * K ^ 2 * η ≤ 1 := by linarith
  have hηs2 : 20000 * K ^ 4 * η ≤ 1 := by linarith
  obtain ⟨hX1, hX1', hX2, hX3⟩ := nb_X (n : ℝ) p θ₁ θ₂ θ₃ hnp ht1 ht2 ht3
  have hb0 : 0 ≤ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) := by positivity
  have hb2 : (2 * (K * Real.sqrt (p ^ 2 * n * Real.log n))) ^ 2 =
      4 * K ^ 2 * (p ^ 2 * n * Real.log n) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hθb := nb_tri K p n θ₁ η (Real.log n) _ hn0 hL0 hL hX1 hb0 hb2 hηs1 hK2η
  refine ⟨?_, fun a l => (nb_Q K p n θ₁ η _ _ _ hK.le hn1 hp0.le hp1 hL0 hL hX1' hb0 hb2 hηs2 hK4η
      (Qc_bound K p H hK.le hp0.le hp1 hE a l)).1,
    fun a l => (nb_Q K p n θ₁ η _ _ _ hK.le hn1 hp0.le hp1 hL0 hL hX1' hb0 hb2 hηs2 hK4η
      (Qc_bound K p H hK.le hp0.le hp1 hE a l)).2,
    nb_Dg K p n θ₁ _ hp0.le (Dg_bound K p H hp0.le hp1 hE) ht1,
    fun a l hal => nb_R4sq K p n θ₂ _ hp0.le hp1 (R4_bound K p H hE a l hal) hX2,
    fun a l hal => nb_Rdsq K p n θ₃ _ hp0.le hp1 (Rd_bound K p H hE a l hal) hX3⟩
  intro a l hal
  have hLt := Ltri_bound K p H hE a l hal
  have h1 : |θ₁ * Ltri (centredAdj p H) a l| ≤ 1 / 4 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hLt (abs_nonneg _)).trans hθb
  have h2 := nb_R4 K p n θ₂ η _ hn0 (R4_bound K p H hE a l hal) ht2 hη1 hηs1 hK2η
  have h3 := nb_Rd K p n θ₃ η _ hn0 hp0.le hp1 (Rd_bound K p H hE a l hal) ht3 hη1 hηs1 hK2η
  have h4 := abs_add_le (θ₁ * Ltri (centredAdj p H) a l + θ₂ * R4 (centredAdj p H) a l)
    (θ₃ * Rd (centredAdj p H) a l)
  have h5 := abs_add_le (θ₁ * Ltri (centredAdj p H) a l) (θ₂ * R4 (centredAdj p H) a l)
  linarith

end RBE

open Finset RGGThreshold

namespace RBE
variable {n : ℕ}

noncomputable def Fq (p θ₁ θ₂ θ₃ : ℝ) (q : Pr n) (x : Pr n → Bool) : ℝ :=
  θ₁ * Ltri (centredAdj p (gx x)) q.1.1 q.1.2 + θ₂ * R4 (centredAdj p (gx x)) q.1.1 q.1.2 +
    θ₃ * Rd (centredAdj p (gx x)) q.1.1 q.1.2

noncomputable def Gq (p μ : ℝ) (q : Pr n) (x : Pr n → Bool) : ℝ :=
  μ * Qc (centredAdj p (gx x)) q.1.1 q.1.2

lemma signed_eq (p θ₁ θ₂ θ₃ : ℝ) (x : Pr n → Bool) :
    θ₁ * signedTri p (gx x) Finset.univ + θ₂ * signedC4 p (gx x) Finset.univ +
      θ₃ * signedDia p (gx x) Finset.univ = ∑ q : Pr n, Fq p θ₁ θ₂ θ₃ q x * xiB p (x q) := by
  have hT : signedTri p (gx x) Finset.univ = ∑ a, ∑ l, if a < l then
      centredAdj p (gx x) a l * Ltri (centredAdj p (gx x)) a l else 0 := by
    unfold signedTri; exact I1 _
  have hC : signedC4 p (gx x) Finset.univ = ∑ a, ∑ l, if a < l then
      centredAdj p (gx x) a l * R4 (centredAdj p (gx x)) a l else 0 := by
    unfold signedC4; exact I2 _ (cadj_symm p (gx x))
  have hD : signedDia p (gx x) Finset.univ = ∑ a, ∑ l, if a < l then
      centredAdj p (gx x) a l * Rd (centredAdj p (gx x)) a l else 0 := by
    unfold signedDia; exact I3 _ (cadj_symm p (gx x))
  rw [hT, hC, hD, expose p x (Ltri (centredAdj p (gx x))), expose p x (R4 (centredAdj p (gx x))),
    expose p x (Rd (centredAdj p (gx x))), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Fq]; ring

lemma Fq_pred (p θ₁ θ₂ θ₃ : ℝ) : ∀ (a : Pr n) (x y : Pr n → Bool),
    (∀ b, rk b < rk a → x b = y b) → Fq p θ₁ θ₂ θ₃ a x = Fq p θ₁ θ₂ θ₃ a y := by
  intro a x y hxy
  simp only [Fq]
  rw [Ltri_congr p x y a hxy, R4_congr p x y a hxy, Rd_congr p x y a hxy]

lemma Gq_pred (p μ : ℝ) : ∀ (a : Pr n) (x y : Pr n → Bool),
    (∀ b, rk b < rk a → x b = y b) → Gq p μ a x = Gq p μ a y := by
  intro a x y hxy
  simp only [Gq]
  rw [Qc_congr p x y a hxy]

lemma Lsq_eq (p : ℝ) (x : Pr n → Bool) :
    ∑ a : Pr n, Ltri (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 =
      Dg (centredAdj p (gx x)) + ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q) := by
  rw [show (∑ a : Pr n, Ltri (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2) =
      ∑ a, ∑ l, if a < l then Ltri (centredAdj p (gx x)) a l ^ 2 else 0 from
      sum_pr (fun a l => Ltri (centredAdj p (gx x)) a l ^ 2), I4, expose p x (Qc (centredAdj p (gx x)))]

open Classical in
theorem er_expmom : ∀ K : ℝ, 0 < K → ∃ c₀ M : ℝ, 0 < c₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ θ₁ θ₂ θ₃ : ℝ, |θ₁| ≤ c₀ / ((n : ℝ) * p) ^ (3 / 2 : ℝ) → |θ₂| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    |θ₃| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    ∑ H : SimpleGraph (Fin n), (if InEw K n p H then RGGDetect.erWeight p H *
      Real.exp (θ₁ * signedTri p H Finset.univ + θ₂ * signedC4 p H Finset.univ +
        θ₃ * signedDia p H Finset.univ) else 0) ≤ M := by
  intro K hK
  have hDen : 0 < 20000 * K ^ 4 + 200 * K ^ 2 + 1 := by positivity
  set η : ℝ := 1 / (20000 * K ^ 4 + 200 * K ^ 2 + 1) with hηdef
  have hη : 0 < η := by positivity
  have hηK : (20000 * K ^ 4 + 200 * K ^ 2 + 1) * η = 1 := by rw [hηdef]; field_simp
  have hη1 : η ≤ 1 := by
    have h0 : 0 ≤ (20000 * K ^ 4 + 200 * K ^ 2) * η := by positivity
    linarith
  refine ⟨1, 1 + Real.exp (12 * K ^ 2 + 204 * K ^ 4) * (1 + Real.exp 1), one_pos,
    ⌈1 / η ^ 2⌉₊ + 2, ?_⟩
  intro n hn p hpl hpu θ₁ θ₂ θ₃ h1 h2 h3
  obtain ⟨hn1, hp0, hnp, hL0, hL, hηn⟩ := basic_facts η hη hη1 n hn p hpl
  obtain ⟨ht1, ht2, ht3⟩ := theta_facts (n : ℝ) p θ₁ θ₂ θ₃ hnp h1 h2 h3
  have hp1 : p ≤ 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hW0 : ∀ x : Pr n → Bool, 0 ≤ ∏ q, wB p (x q) :=
    fun x => Finset.prod_nonneg (fun a _ => wB_nonneg hp0.le hp1 _)

  have e0 := er_sum_eq p (fun H => if InEw K n p H then Real.exp (θ₁ * signedTri p H Finset.univ +
    θ₂ * signedC4 p H Finset.univ + θ₃ * signedDia p H Finset.univ) else 0)
  simp only [mul_ite, mul_zero] at e0
  rw [e0]
  have e1 : (∑ x : Pr n → Bool, if InEw K n p (gx x) then (∏ q, wB p (x q)) *
      Real.exp (θ₁ * signedTri p (gx x) Finset.univ + θ₂ * signedC4 p (gx x) Finset.univ +
        θ₃ * signedDia p (gx x) Finset.univ) else 0) =
      ∑ x : Pr n → Bool, (∏ q, wB p (x q)) * (if InEw K n p (gx x) then
        Real.exp (∑ q : Pr n, Fq p θ₁ θ₂ θ₃ q x * xiB p (x q)) else 0) :=
    Finset.sum_congr rfl (fun x _ => by rw [signed_eq, mul_ite, mul_zero])
  rw [e1]

  have hcs1 := cs_step rk (rk_inj n) p hp0.le hp1 (Fq p θ₁ θ₂ θ₃) (Fq_pred p θ₁ θ₂ θ₃)
    (fun x => InEw K n p (gx x))
    (fun x => (12 * K ^ 2 + 204 * K ^ 4) + 12 * p * θ₁ ^ 2 *
      ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q)) (by
      intro x hx
      obtain ⟨b1, -, -, b4, b5, b6⟩ := onE_bounds K p θ₁ θ₂ θ₃ η (gx x) hK hp0 hp1 hx hn1 hnp
        hL0 hL hη hηK hηn ht1 ht2 ht3
      refine ⟨fun a => b1 a.1.1 a.1.2 a.2, ?_⟩
      have hpt : ∀ a : Pr n, 4 * p * Fq p θ₁ θ₂ θ₃ a x ^ 2 ≤
          12 * p * θ₁ ^ 2 * Ltri (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 +
          (12 * p * θ₂ ^ 2 * R4 (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 +
            12 * p * θ₃ ^ 2 * Rd (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2) := by
        intro a
        have := three_sq p (θ₁ * Ltri (centredAdj p (gx x)) a.1.1 a.1.2)
          (θ₂ * R4 (centredAdj p (gx x)) a.1.1 a.1.2) (θ₃ * Rd (centredAdj p (gx x)) a.1.1 a.1.2)
          hp0.le
        simp only [Fq]
        linarith
      have hs1 : ∑ a : Pr n, 12 * p * θ₂ ^ 2 * R4 (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 ≤
          12 * K ^ 4 :=
        sum_pr_le' _ _ hn0 (by positivity) (fun a => b5 a.1.1 a.1.2 a.2)
      have hs2 : ∑ a : Pr n, 12 * p * θ₃ ^ 2 * Rd (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 ≤
          192 * K ^ 4 :=
        sum_pr_le' _ _ hn0 (by positivity) (fun a => b6 a.1.1 a.1.2 a.2)
      have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt a)
      have hL2 : ∑ a : Pr n, 12 * p * θ₁ ^ 2 * Ltri (centredAdj p (gx x)) a.1.1 a.1.2 ^ 2 =
          12 * p * θ₁ ^ 2 * (Dg (centredAdj p (gx x)) +
          ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q)) := by
        rw [← Lsq_eq, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hL2] at hsum
      have e : 12 * p * θ₁ ^ 2 * (Dg (centredAdj p (gx x)) +
          ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q)) =
          12 * p * θ₁ ^ 2 * Dg (centredAdj p (gx x)) + 12 * p * θ₁ ^ 2 *
          ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q) := by ring
      linarith)
  refine hcs1.trans ?_

  have hcs2 := cs_step rk (rk_inj n) p hp0.le hp1 (Gq p (12 * p * θ₁ ^ 2)) (Gq_pred p _)
    (fun x => InEw K n p (gx x)) (fun _ => 1) (by
      intro x hx
      obtain ⟨-, b2, b3, -, -, -⟩ := onE_bounds K p θ₁ θ₂ θ₃ η (gx x) hK hp0 hp1 hx hn1 hnp
        hL0 hL hη hηK hηn ht1 ht2 ht3
      exact ⟨fun a => b2 a.1.1 a.1.2, sum_pr_le' _ _ hn0 zero_le_one (fun a => b3 a.1.1 a.1.2)⟩)
  have e2 : (∑ x : Pr n → Bool, (∏ q, wB p (x q)) * (if InEw K n p (gx x) then
      Real.exp ((12 * K ^ 2 + 204 * K ^ 4) + 12 * p * θ₁ ^ 2 *
        ∑ q : Pr n, Qc (centredAdj p (gx x)) q.1.1 q.1.2 * xiB p (x q)) else 0)) =
      Real.exp (12 * K ^ 2 + 204 * K ^ 4) * ∑ x : Pr n → Bool, (∏ q, wB p (x q)) *
        (if InEw K n p (gx x) then Real.exp (∑ q : Pr n, Gq p (12 * p * θ₁ ^ 2) q x * xiB p (x q))
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs
    · rw [Real.exp_add, Finset.mul_sum]
      simp only [Gq, mul_assoc]
      ring
    · simp
  have e3 : (∑ x : Pr n → Bool, (∏ q, wB p (x q)) *
      (if InEw K n p (gx x) then Real.exp ((fun _ => (1 : ℝ)) x) else 0)) ≤ Real.exp 1 := by
    calc _ ≤ ∑ x : Pr n → Bool, (∏ q, wB p (x q)) * Real.exp 1 :=
          Finset.sum_le_sum (fun x _ => by
            split_ifs
            · exact le_rfl
            · exact mul_le_mul_of_nonneg_left (Real.exp_pos 1).le (hW0 x))
      _ = Real.exp 1 := by rw [← Finset.sum_mul, sumW_eq_one, one_mul]
  have h4 : Real.sqrt (Real.exp 1) ≤ 1 + Real.exp 1 := sqrt_le_one_add _ (Real.exp_pos 1).le
  have hS2 := (hcs2.trans (Real.sqrt_le_sqrt e3)).trans h4
  rw [e2]
  have hT : Real.exp (12 * K ^ 2 + 204 * K ^ 4) * ∑ x : Pr n → Bool, (∏ q, wB p (x q)) *
        (if InEw K n p (gx x) then Real.exp (∑ q : Pr n, Gq p (12 * p * θ₁ ^ 2) q x * xiB p (x q))
          else 0) ≤ Real.exp (12 * K ^ 2 + 204 * K ^ 4) * (1 + Real.exp 1) :=
    mul_le_mul_of_nonneg_left hS2 (Real.exp_pos _).le
  exact (Real.sqrt_le_sqrt hT).trans (sqrt_le_one_add _ (by positivity))

end RBE

open RGGThreshold in
open Classical in
theorem solution : ∀ K : ℝ, 0 < K → ∃ c₀ M : ℝ, 0 < c₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ θ₁ θ₂ θ₃ : ℝ, |θ₁| ≤ c₀ / ((n : ℝ) * p) ^ (3 / 2 : ℝ) → |θ₂| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    |θ₃| ≤ c₀ / ((n : ℝ) * p) ^ 3 →
    ∑ H : SimpleGraph (Fin n), (if InEw K n p H then RGGDetect.erWeight p H *
      Real.exp (θ₁ * signedTri p H Finset.univ + θ₂ * signedC4 p H Finset.univ +
        θ₃ * signedDia p H Finset.univ) else 0) ≤ M :=
  RBE.er_expmom
