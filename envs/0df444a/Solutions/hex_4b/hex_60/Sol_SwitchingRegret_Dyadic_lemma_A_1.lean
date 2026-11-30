-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:01:09.272185+00:00
-- url     : https://prove2.me/submissions/15eb9dd6-4cad-4973-9e5b-2af769a676c7

import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts

open MeasureTheory

namespace SwitchingRegret.Dyadic.A1


theorem exp_neg_le_quad {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  let g : ℝ → ℝ := fun v => 1 - v + v ^ 2 / 2 - Real.exp (-v)
  have hd : ∀ x, HasDerivAt g (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2) (-1 + x) x := by
      have := ((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)
      exact this.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-x)) x := by
      have := (hasDerivAt_neg x).exp
      exact this.congr_deriv (by simp)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hd x).continuousAt.continuousWithinAt)
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      have := Real.add_one_le_exp (-x)
      linarith
  have := hmono (Set.self_mem_Ici) (show v ∈ Set.Ici (0:ℝ) from hv) hv
  simp [g] at this
  linarith

theorem finiteKL_eq {ι : Type*} [Fintype ι] (x v : ι → ℝ) (hv : ∀ a, v a ≠ 0) :
    finiteKL x v = ∑ a, x a * (Real.log (x a) - Real.log (v a)) := by
  unfold finiteKL
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · simp [h]
  · rw [Real.log_div h (hv a)]

theorem finiteKL_nonneg {ι : Type*} [Fintype ι] (x v : ι → ℝ) (hx0 : ∀ a, 0 ≤ x a)
    (hx1 : ∑ a, x a = 1) (hv : ∀ a, 0 < v a) (hv1 : ∑ a, v a = 1) : 0 ≤ finiteKL x v := by
  have : ∑ a, (x a - v a) ≤ finiteKL x v := by
    unfold finiteKL
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with h
    · rw [h]; linarith [hv a]
    · have hxa : 0 < x a := lt_of_le_of_ne (hx0 a) (Ne.symm h)
      have hl := Real.log_le_sub_one_of_pos (div_pos (hv a) hxa)
      rw [show x a / v a = (v a / x a)⁻¹ by rw [inv_div], Real.log_inv]
      have : x a * (v a / x a - 1) = v a - x a := by field_simp
      nlinarith
  rw [Finset.sum_sub_distrib, hx1, hv1] at this
  linarith

theorem expUpdate_pos' {ι : Type*} [Fintype ι] [Nonempty ι] (w y : ι → ℝ) (r : ℝ)
    (hw : ∀ a, 0 < w a) : (∀ a, 0 < expUpdate w y r a) ∧ ∑ a, expUpdate w y r a = 1 := by
  have hZ : 0 < ∑ k, w k * Real.exp (-r * y k) :=
    Finset.sum_pos (fun k _ => mul_pos (hw k) (Real.exp_pos _)) Finset.univ_nonempty
  refine ⟨fun a => div_pos (mul_pos (hw a) (Real.exp_pos _)) hZ, ?_⟩
  unfold expUpdate
  rw [← Finset.sum_div]; exact div_self hZ.ne'

theorem kl_step {ι : Type*} [Fintype ι] [Nonempty ι] (w y ub : ι → ℝ) (r : ℝ)
    (hw : ∀ a, 0 < w a) (hw1 : ∑ a, w a = 1) (hy : ∀ a, 0 ≤ y a) (hr : 0 < r)
    (hu1 : ∑ a, ub a = 1) :
    r * ∑ a, (w a - ub a) * y a ≤
      finiteKL ub w - finiteKL ub (expUpdate w y r) + r ^ 2 / 2 * ∑ a, w a * y a ^ 2 := by
  set Z := ∑ k, w k * Real.exp (-r * y k) with hZdef
  have hZ : 0 < Z :=
    Finset.sum_pos (fun k _ => mul_pos (hw k) (Real.exp_pos _)) Finset.univ_nonempty
  have hpos := (expUpdate_pos' w y r hw).1
  rw [finiteKL_eq _ _ (fun a => (hw a).ne'), finiteKL_eq _ _ (fun a => (hpos a).ne')]
  have hlog : ∀ a, Real.log (expUpdate w y r a) = Real.log (w a) - r * y a - Real.log Z := by
    intro a
    unfold expUpdate
    rw [Real.log_div (mul_pos (hw a) (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul (hw a).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdiff : ∑ a, ub a * (Real.log (ub a) - Real.log (w a)) -
      ∑ a, ub a * (Real.log (ub a) - Real.log (expUpdate w y r a)) =
      -(r * ∑ a, ub a * y a) - Real.log Z := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ a, ub a * (Real.log (ub a) - Real.log (w a)) -
        ub a * (Real.log (ub a) - Real.log (expUpdate w y r a)) =
        -(r * (ub a * y a)) - ub a * Real.log Z := fun a => by rw [hlog a]; ring
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hu1]
    ring
  rw [hdiff]
  have hlogZ : Real.log Z ≤ -r * ∑ a, w a * y a + r ^ 2 / 2 * ∑ a, w a * y a ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hZ
    have h2 : Z - 1 ≤ ∑ a, w a * (-(r * y a) + (r * y a) ^ 2 / 2) := by
      rw [hZdef, ← hw1, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have := exp_neg_le_quad (mul_nonneg hr.le (hy a))
      rw [show -r * y a = -(r * y a) by ring]
      nlinarith [hw a]
    have h3 : ∑ a, w a * (-(r * y a) + (r * y a) ^ 2 / 2) =
        -r * ∑ a, w a * y a + r ^ 2 / 2 * ∑ a, w a * y a ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  have : r * ∑ a, (w a - ub a) * y a = r * ∑ a, w a * y a - r * ∑ a, ub a * y a := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this]
  linarith

open SwitchingRegret.Dyadic

theorem sa_succ {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (t : ℕ) (ht1 : 1 ≤ t) (htau : tau ≤ t) :
    stateAfter ell (fun _ => xi) false tau j t =
      update false t (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [stateAfter, if_neg (by omega)]
  rfl

theorem cont_x {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (t : ℕ) (J : Dyad T) :
    (cont ell j tau xi t).state.x J =
      if J ∈ dyadics T ∧ first J = t then initialX K T
      else (stateAfter ell (fun _ => xi) false tau j (t - 1)).x J := by
  show (launch _ t xi).x J = _
  simp only [launch, Finset.mem_filter]

theorem update_x {K T : ℕ} (t : ℕ) (c : Choice K T) (obs : ℝ) (J : Dyad T) :
    (update false t c obs).x J =
      if c.main then c.state.x J else
        if J ∈ c.state.active then
          intervalUpdate (c.state.x J) c.state.q (estimate c obs J) (c.state.rates J)
        else c.state.x J := by
  unfold update
  simp only [Bool.false_eq_true, false_and, if_false]
  split_ifs <;> simp_all

end SwitchingRegret.Dyadic.A1

namespace SwitchingRegret.Dyadic.A1
open SwitchingRegret.Dyadic

def Y {K : ℕ} (q est : Vec K) : Option (Fin K) → ℝ
  | none => dot q est
  | some i => est i

theorem complete_pos {K : ℕ} (x : Vec K) (hx : ∀ i, 0 < x i) (hm : mass x < 1) :
    (∀ a, 0 < complete x a) ∧ ∑ a, complete x a = 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · cases a with
    | none => show 0 < 1 - mass x; linarith
    | some i => exact hx i
  · rw [Fintype.sum_option]; show 1 - mass x + ∑ i, x i = 1; unfold mass; ring

theorem intervalUpdate_eq {K : ℕ} (x q est : Vec K) (r : ℝ) (i : Fin K) :
    intervalUpdate x q est r i = expUpdate (complete x) (Y q est) r (some i) := by
  unfold intervalUpdate
  congr 1

theorem complete_intervalUpdate {K : ℕ} (x q est : Vec K) (r : ℝ)
    (hx : ∀ a, 0 < complete x a) :
    complete (intervalUpdate x q est r) = expUpdate (complete x) (Y q est) r := by
  have hs := (expUpdate_pos' (complete x) (Y q est) r hx).2
  funext a
  cases a with
  | none =>
    show 1 - mass (intervalUpdate x q est r) = _
    rw [Fintype.sum_option] at hs
    unfold mass
    simp only [intervalUpdate_eq]
    linarith
  | some i => exact intervalUpdate_eq x q est r i


theorem dot_centered {K T : ℕ} (c : Choice K T) (obs : ℝ) (J : Dyad T) (x u : Vec K) :
    dot (fun i => x i - u i) (centered c obs J) =
      ∑ a, (complete x a - complete u a) * Y c.state.q (estimate c obs J) a := by
  rw [Fintype.sum_option]
  simp only [complete, Y, centered, dot, mass]
  rw [show ∑ i, (x i - u i) * (estimate c obs J i - ∑ k, c.state.q k * estimate c obs J k) =
      ∑ i, (x i - u i) * estimate c obs J i - (∑ i, x i - ∑ i, u i) *
        ∑ k, c.state.q k * estimate c obs J k by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring]
  ring

theorem sum_step {s : Finset ℕ} (g : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (m : ℕ)
    (hm : m + 1 ∈ s) :
    ∑ t ∈ s, (if t ≤ m + 1 ∧ p t then g t else 0) =
      ∑ t ∈ s, (if t ≤ m ∧ p t then g t else 0) + (if p (m + 1) then g (m + 1) else 0) := by
  rw [← Finset.add_sum_erase s _ hm, ← Finset.add_sum_erase s _ hm]
  have : ∑ t ∈ s.erase (m + 1), (if t ≤ m + 1 ∧ p t then g t else 0) =
      ∑ t ∈ s.erase (m + 1), (if t ≤ m ∧ p t then g t else 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.ne_of_mem_erase ht
    have h : (t ≤ m + 1 ↔ t ≤ m) := by omega
    simp only [h]
  rw [this]
  simp only [le_refl, true_and, show ¬ (m + 1 ≤ m) by omega, false_and, if_false]
  ring

end SwitchingRegret.Dyadic.A1

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.A1

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (hxi : ∀ a, xi a ∈ Set.Ioo (0 : ℝ) 1)
    (J : Dyad T) (hJ : J ∈ future T tau) (n : ℕ) (hn : n ∈ Finset.Icc 1 T)
    (u : Vec K) (hu : subSimplex u) :
    omdRegret ell j tau xi J n u ≤ finiteKL (complete u) (prior K T) / intervalRate K T j xi J +
      intervalRate K T j xi J / 2 * omdSecondOrder ell j tau xi J n := by
  obtain ⟨-, -, -, hL9, -, heta, -⟩ := constants_facts hK hT
  set r := intervalRate K T j xi J with hrdef
  have hr : 0 < r := by
    have hL : (0 : ℝ) < L T := by exact_mod_cast (show 0 < L T by omega)
    have ha : 0 < alpha T := by unfold alpha; positivity
    have hs := (hxi (.inr (.inr (.inr J)))).1
    simp only [hrdef, intervalRate, rateSeed]
    exact div_pos (mul_pos ha (heta j)) hs
  have hJd := Finset.mem_filter.mp hJ
  have hlast : last J ≤ T := (Finset.mem_filter.mp hJd.1).2
  have hfl : first J ≤ last J := by
    unfold first last
    have := Nat.one_le_two_pow (n := J.2.val)
    nlinarith
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.mp htau).1
  set a := first J with hadef
  have ha1 : 1 ≤ a := le_trans htau1 hJd.2
  set ub := complete u with hubdef
  have hmu : mass u ≤ 1 := hu.2
  have hub0 : ∀ b, 0 ≤ ub b := by
    intro b; cases b with
    | none => show 0 ≤ 1 - mass u; linarith
    | some i => exact hu.1 i
  have hub1 : ∑ b, ub b = 1 := by
    rw [Fintype.sum_option]; show 1 - mass u + ∑ i, u i = 1; unfold mass; ring
  -- abbreviations
  let C : ℕ → Choice K T := fun t => cont ell j tau xi t
  let f : ℕ → ℝ := fun t => dot (fun i => (C t).state.x J i - u i) (centered (C t) (ell t (C t).arm) J)
  let g : ℕ → ℝ := fun t => ∑ b, complete ((C t).state.x J) b *
    (Y (C t).state.q (estimate (C t) (ell t (C t).arm) J) b) ^ 2
  let Q : ℕ → Vec K := fun t => (stateAfter ell (fun _ => xi) false tau j t).x J
  let S : ℕ → ℝ := fun m => ∑ t ∈ rounds J, if t ≤ m ∧ (C t).main = false then f t else 0
  let S2 : ℕ → ℝ := fun m => ∑ t ∈ rounds J, if t ≤ m ∧ (C t).main = false then g t else 0
  have hS : omdRegret ell j tau xi J n u = S n := by
    unfold omdRegret; rw [Finset.sum_filter]
  have hS2 : omdSecondOrder ell j tau xi J n = S2 n := by
    unfold omdSecondOrder; rw [Finset.sum_filter]; rfl
  have hprior : complete (initialX K T) = prior K T := by
    funext b; cases b with
    | none =>
      show 1 - mass (initialX K T) = (T : ℝ) / (T + 1)
      unfold mass initialX
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne K)
      field_simp; ring
    | some i => rfl
  have hinitpos : ∀ i, 0 < initialX K T i := fun i => by
    unfold initialX; have : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    positivity
  have hinitmass : mass (initialX K T) < 1 := by
    unfold mass initialX
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    rw [mul_one_div, div_lt_one (by positivity)]
    have : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    nlinarith
  have hpriorpos := complete_pos _ hinitpos hinitmass
  rw [hprior] at hpriorpos
  -- per round
  have hround : ∀ t, a ≤ t → t ≤ last J →
      (∀ b, 0 < complete (Q t) b) ∧ (∑ b, complete (Q t) b = 1) ∧
      r * (if (C t).main = false then f t else 0) ≤
        finiteKL ub (complete ((C t).state.x J)) - finiteKL ub (complete (Q t)) +
          r ^ 2 / 2 * (if (C t).main = false then g t else 0) := by
    intro t hat htl
    have htI : t ∈ Finset.Icc tau T := Finset.mem_Icc.mpr ⟨le_trans hJd.2 hat, le_trans htl hlast⟩
    obtain ⟨-, -, hqs, -, hps, -, hact, hrates, hxpos, hmass, -⟩ :=
      cont_invariants hK hT ell hell j tau hj htau xi t htI
    have hw := complete_pos _ (hxpos J) (hmass J)
    have hJact : J ∈ (C t).state.active := (hact J).mpr ⟨hJ, hat, htl⟩
    have hQ : Q t = (update false t (C t) (ell t (C t).arm)).x J := by
      show (stateAfter ell (fun _ => xi) false tau j t).x J = _
      rw [sa_succ ell j tau xi t (le_trans ha1 hat) (le_trans hJd.2 hat)]
    rw [update_x] at hQ
    cases hmain : (C t).main with
    | true =>
      rw [hmain, if_pos rfl] at hQ
      rw [hQ]
      refine ⟨hw.1, hw.2, ?_⟩
      simp
    | false =>
      rw [hmain, if_neg (by simp), if_pos hJact] at hQ
      have hrt : (C t).state.rates J = r := hrates J hJact
      rw [hrt] at hQ
      have hcQ : complete (Q t) = expUpdate (complete ((C t).state.x J))
          (Y (C t).state.q (estimate (C t) (ell t (C t).arm) J)) r := by
        rw [hQ]; exact complete_intervalUpdate _ _ _ _ hw.1
      have hest : ∀ i, 0 ≤ estimate (C t) (ell t (C t).arm) J i := by
        intro i
        unfold estimate
        split_ifs
        · have h1 := (hell t (Finset.mem_Icc.mpr ⟨le_trans ha1 hat, le_trans htl hlast⟩) (C t).arm).1
          have h2 := hps.1 (C t).arm
          rw [hrt]; positivity
        · exact le_refl _
      have hy : ∀ b, 0 ≤ Y (C t).state.q (estimate (C t) (ell t (C t).arm) J) b := by
        intro b; cases b with
        | none =>
          show 0 ≤ dot _ _
          exact Finset.sum_nonneg fun k _ => mul_nonneg (hqs.1 k) (hest k)
        | some i => exact hest i
      have hpos' := expUpdate_pos' (complete ((C t).state.x J))
        (Y (C t).state.q (estimate (C t) (ell t (C t).arm) J)) r hw.1
      rw [hcQ]
      refine ⟨hpos'.1, hpos'.2, ?_⟩
      simp only []
      have := kl_step _ _ ub r hw.1 hw.2 hy hr hub1
      have hfe : f t = ∑ b, (complete ((C t).state.x J) b - ub b) *
          Y (C t).state.q (estimate (C t) (ell t (C t).arm) J) b := dot_centered _ _ _ _ _
      rw [hfe]
      exact this
  -- S below a vanishes
  have hzero : ∀ m, m < a → S m = 0 ∧ S2 m = 0 := by
    intro m hm
    constructor <;>
    · refine Finset.sum_eq_zero fun t ht => ?_
      have : a ≤ t := (Finset.mem_Icc.mp ht).1
      rw [if_neg (by omega)]
  have hind : ∀ k, a + k ≤ last J →
      r * S (a + k) ≤ finiteKL ub (prior K T) - finiteKL ub (complete (Q (a + k))) +
        r ^ 2 / 2 * S2 (a + k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hmem : (a - 1) + 1 ∈ rounds J := by
        rw [show a - 1 + 1 = a by omega]; exact Finset.mem_Icc.mpr ⟨le_refl _, hfl⟩
      have e1 := sum_step (s := rounds J) f (fun t => (C t).main = false) (a - 1) hmem
      have e2 := sum_step (s := rounds J) g (fun t => (C t).main = false) (a - 1) hmem
      rw [show a - 1 + 1 = a by omega] at e1 e2
      obtain ⟨z1, z2⟩ := hzero (a - 1) (by omega)
      have hS_a : S a = (if (C a).main = false then f a else 0) := by
        show (∑ t ∈ rounds J, _) = _; rw [e1]; rw [show (∑ t ∈ rounds J, _) = S (a - 1) from rfl, z1]; ring
      have hS2_a : S2 a = (if (C a).main = false then g a else 0) := by
        show (∑ t ∈ rounds J, _) = _; rw [e2]; rw [show (∑ t ∈ rounds J, _) = S2 (a - 1) from rfl, z2]; ring
      obtain ⟨-, -, h⟩ := hround a (le_refl _) hfl
      have hxa : (C a).state.x J = initialX K T := by
        show (cont ell j tau xi a).state.x J = _
        rw [cont_x, if_pos ⟨hJd.1, rfl⟩]
      rw [hxa, hprior] at h
      simp only [Nat.add_zero]
      rw [hS_a, hS2_a]; exact h
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hmem : (a + k) + 1 ∈ rounds J := Finset.mem_Icc.mpr ⟨by omega, hk⟩
      have e1 := sum_step (s := rounds J) f (fun t => (C t).main = false) (a + k) hmem
      have e2 := sum_step (s := rounds J) g (fun t => (C t).main = false) (a + k) hmem
      obtain ⟨-, -, h⟩ := hround (a + k + 1) (by omega) hk
      have hxa : (C (a + k + 1)).state.x J = Q (a + k) := by
        show (cont ell j tau xi (a + k + 1)).state.x J = _
        rw [cont_x, if_neg (by omega)]
        rfl
      rw [hxa] at h
      have hS' : S (a + (k + 1)) = S (a + k) + (if (C (a + k + 1)).main = false then f (a + k + 1) else 0) := e1
      have hS2' : S2 (a + (k + 1)) = S2 (a + k) + (if (C (a + k + 1)).main = false then g (a + k + 1) else 0) := e2
      rw [hS', hS2', show a + (k + 1) = a + k + 1 by ring]
      nlinarith
  rw [hS, hS2]
  have hKLp : 0 ≤ finiteKL ub (prior K T) :=
    finiteKL_nonneg _ _ hub0 hub1 hpriorpos.1 hpriorpos.2
  by_cases hna : n < a
  · obtain ⟨z1, z2⟩ := hzero n hna
    rw [z1, z2]
    have : 0 ≤ finiteKL ub (prior K T) / r := div_nonneg hKLp hr.le
    linarith
  · set m := min n (last J) with hmdef
    have hSm : S n = S m ∧ S2 n = S2 m := by
      constructor <;>
      · refine Finset.sum_congr rfl fun t ht => ?_
        have : t ≤ last J := (Finset.mem_Icc.mp ht).2
        have h : (t ≤ n ↔ t ≤ m) := by rw [hmdef]; omega
        simp only [h]
    rw [hSm.1, hSm.2]
    have hk := hind (m - a) (by omega)
    rw [show a + (m - a) = m by omega] at hk
    obtain ⟨hQp, hQs, -⟩ := hround m (by omega) (by omega)
    have hKLQ := finiteKL_nonneg _ _ hub0 hub1 hQp hQs
    have h1 : finiteKL ub (prior K T) / r + r / 2 * S2 m - S m =
        (finiteKL ub (prior K T) + r ^ 2 / 2 * S2 m - r * S m) / r := by
      field_simp
    have h2 : 0 ≤ (finiteKL ub (prior K T) + r ^ 2 / 2 * S2 m - r * S m) / r :=
      div_nonneg (by linarith) hr.le
    linarith
