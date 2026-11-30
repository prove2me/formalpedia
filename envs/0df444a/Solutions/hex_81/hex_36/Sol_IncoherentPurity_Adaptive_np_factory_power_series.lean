-- Prove2me | solution 1 for IncoherentPurity.Adaptive.np_factory_power_series
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:36.241895+00:00
-- url     : https://prove2.me/submissions/6e4f00f6-bdb3-4bc0-9dfa-a987903443b2

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_c9.hex_57.Thm_IncoherentPurity_Adaptive_np_double_factory
import Theorems.hex_b4.hex_43.Thm_IncoherentPurity_Adaptive_np_factory_mul
import Theorems.hex_e4.hex_33.Thm_IncoherentPurity_Adaptive_np_factory_comp

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

namespace AuxAF

/-- weight of a flip sequence under a `p`-coin -/
def wt (p : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ := ∏ i, (if x i then p else 1 - p)

/-- expectation of a function of the first `n` flips -/
def E (p : ℝ) (n : ℕ) (φ : (Fin n → Bool) → ℝ) : ℝ := ∑ x, wt p x * φ x

/-- Pathwise sandwich: lower/upper conditional output probabilities. -/
structure PathSandwich (a b : ℝ) (f : ℝ → ℝ) where
  L : (n : ℕ) → (Fin n → Bool) → ℝ
  M : (n : ℕ) → (Fin n → Bool) → ℝ
  C : ℝ
  L_nonneg : ∀ n x, 0 ≤ L n x
  L_le_M : ∀ n x, L n x ≤ M n x
  M_le_one : ∀ n x, M n x ≤ 1
  L_mono : ∀ n (x : Fin (n+1) → Bool), L n (Fin.init x) ≤ L (n+1) x
  M_anti : ∀ n (x : Fin (n+1) → Bool), M (n+1) x ≤ M n (Fin.init x)
  low : ∀ p ∈ Set.Icc a b, ∀ n, E p n (L n) ≤ f p
  upp : ∀ p ∈ Set.Icc a b, ∀ n, f p ≤ E p n (M n)
  summ : ∀ p ∈ Set.Icc a b, ∀ N,
    ∑ n ∈ Finset.range N, E p n (fun x => M n x - L n x) ≤ C

variable {a b : ℝ} {f : ℝ → ℝ}

def pre {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j ≤ n) : Fin j → Bool :=
  fun i => x ⟨i, lt_of_lt_of_le i.isLt hj⟩

lemma pre_init {n : ℕ} (x : Fin n → Bool) (j : ℕ) (hj : j + 1 ≤ n) :
    Fin.init (pre x (j+1) hj) = pre x j (by omega) := rfl

lemma pre_self {n : ℕ} (x : Fin n → Bool) : pre x n le_rfl = x := rfl

lemma chain (S : PathSandwich a b f) {n : ℕ} (x : Fin n → Bool) :
    ∀ k (hk : k ≤ n) j (hj : j ≤ k),
      S.L j (pre x j (hj.trans hk)) ≤ S.L k (pre x k hk) ∧
      S.M k (pre x k hk) ≤ S.M j (pre x j (hj.trans hk)) := by
  intro k
  induction k with
  | zero => intro hk j hj; obtain rfl : j = 0 := by omega
            exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_ge j (k+1) with h | h
    · obtain ⟨h1, h2⟩ := ih (by omega) j (by omega)
      have e1 := S.L_mono k (pre x (k+1) hk)
      have e2 := S.M_anti k (pre x (k+1) hk)
      rw [pre_init] at e1 e2
      exact ⟨h1.trans e1, e2.trans h2⟩
    · obtain rfl : j = k + 1 := by omega
      exact ⟨le_rfl, le_rfl⟩

def factory (S : PathSandwich a b f) : CoinFactory where
  Seed := ℝ
  seedMS := inferInstance
  seedLaw := volume.restrict (Set.Ico (0:ℝ) 1)
  seed_probability := ⟨by simp⟩
  decision n h := if h.1 < S.L n h.2 then Sum.inr true
    else if S.M n h.2 ≤ h.1 then Sum.inr false else Sum.inl ()
  measurable_decision n := by
    refine measurable_from_prod_countable_left fun x => ?_
    exact Measurable.ite (measurableSet_Iio (a := S.L n x)) measurable_const
      (Measurable.ite (measurableSet_Ici (a := S.M n x)) measurable_const measurable_const)

lemma dec_inl (S : PathSandwich a b f) (n : ℕ) (u : ℝ) (x : Fin n → Bool) :
    (factory S).decision n (u, x) = Sum.inl () ↔ S.L n x ≤ u ∧ u < S.M n x := by
  simp only [factory]
  split_ifs with h1 h2 <;> simp_all

lemma undecided_iff (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    (∀ j (hj : j < m + 1), (factory S).decision j (u, fun i => x ⟨i, lt_trans i.isLt hj⟩)
      = Sum.inl ()) ↔ S.L m (Fin.init x) ≤ u ∧ u < S.M m (Fin.init x) := by
  constructor
  · intro h
    exact (dec_inl S m u _).1 (h m (by omega))
  · rintro ⟨h1, h2⟩ j hj
    rw [dec_inl]
    obtain ⟨c1, c2⟩ := chain S x m (by omega) j (by omega)
    exact ⟨c1.trans h1, h2.trans_le c2⟩

lemma stops_zero_true (S : PathSandwich a b f) (u : ℝ) (x : Fin 0 → Bool) :
    stopsAt (factory S) 0 true (u, x) ↔ u < S.L 0 x := by
  simp only [stopsAt, factory]
  split_ifs with h1 h2 <;> simp_all

lemma stops_zero_false (S : PathSandwich a b f) (u : ℝ) (x : Fin 0 → Bool) :
    stopsAt (factory S) 0 false (u, x) ↔ S.M 0 x ≤ u := by
  simp only [stopsAt, factory]
  have := S.L_le_M 0 x
  split_ifs with h1 h2 <;> simp_all
  linarith

lemma stops_succ_true (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    stopsAt (factory S) (m+1) true (u, x) ↔ S.L m (Fin.init x) ≤ u ∧ u < S.L (m+1) x := by
  unfold stopsAt
  rw [undecided_iff]
  have hd : (factory S).decision (m+1) (u, x) = Sum.inr true ↔ u < S.L (m+1) x := by
    simp only [factory]; split_ifs <;> simp_all
  rw [hd]
  have e1 := S.L_le_M (m+1) x
  have e2 := S.M_anti m x
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩

lemma stops_succ_false (S : PathSandwich a b f) (m : ℕ) (u : ℝ) (x : Fin (m+1) → Bool) :
    stopsAt (factory S) (m+1) false (u, x) ↔ S.M (m+1) x ≤ u ∧ u < S.M m (Fin.init x) := by
  unfold stopsAt
  rw [undecided_iff]
  have e1 := S.L_le_M (m+1) x
  have e3 := S.L_mono m x
  have hd : (factory S).decision (m+1) (u, x) = Sum.inr false ↔ S.M (m+1) x ≤ u := by
    simp only [factory]; split_ifs <;> simp_all; linarith
  rw [hd]
  constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩


instance coinLaw_finite (p : ℝ) : IsFiniteMeasure (coinLaw p) :=
  ⟨by simp [coinLaw]⟩

lemma coinLaw_true (p : ℝ) : coinLaw p {true} = ENNReal.ofReal p := by
  simp [coinLaw]
lemma coinLaw_false (p : ℝ) : coinLaw p {false} = ENNReal.ofReal (1 - p) := by
  simp [coinLaw]

lemma wt_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (x : Fin n → Bool) : 0 ≤ wt p x := by
  unfold wt
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith [hp.1, hp.2]

lemma pi_coin_singleton {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (x : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => coinLaw p) {x} = ENNReal.ofReal (wt p x) := by
  rw [Measure.pi_singleton, wt, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp [coinLaw_true, coinLaw_false]
  · intro i _; split_ifs <;> linarith [hp.1, hp.2]

lemma prod_measure {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (I : (Fin n → Bool) → Set ℝ)
    (hI : ∀ x, MeasurableSet (I x)) :
    ((volume.restrict (Set.Ico (0:ℝ) 1)).prod (Measure.pi fun _ : Fin n => coinLaw p))
      {h | h.1 ∈ I h.2} = ∑ x, ENNReal.ofReal (wt p x) * volume (I x ∩ Set.Ico 0 1) := by
  have hs : MeasurableSet {h : ℝ × (Fin n → Bool) | h.1 ∈ I h.2} := by
    have : {h : ℝ × (Fin n → Bool) | h.1 ∈ I h.2} = ⋃ x, I x ×ˢ {x} := by
      ext ⟨u, y⟩; simp
    rw [this]
    exact MeasurableSet.iUnion fun x => (hI x).prod (measurableSet_singleton x)
  rw [Measure.prod_apply_symm hs, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pi_coin_singleton hp, mul_comm]
  congr 1
  exact Measure.restrict_apply (hI x)

lemma marginal (p : ℝ) (m : ℕ) (φ : (Fin m → Bool) → ℝ) :
    ∑ x : Fin (m+1) → Bool, wt p x * φ (Fin.init x) = E p m φ := by
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  have hw : ∀ (y : Fin m → Bool) (c : Bool),
      wt p (fun i => Fin.snoc (α := fun _ => Bool) y c i) = wt p y * (if c then p else 1 - p) := by
    intro y c
    simp only [wt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hi : ∀ (y : Fin m → Bool) (c : Bool),
      Fin.init (fun i => Fin.snoc (α := fun _ => Bool) y c i) = y := fun y c => Fin.init_snoc _ _
  simp only [hw, hi, E, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

lemma E_zero (p : ℝ) (φ : (Fin 0 → Bool) → ℝ) (x : Fin 0 → Bool) : E p 0 φ = φ x := by
  simp [E, wt, Subsingleton.elim _ x]


lemma stopMass_eq (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (c : Bool)
    (I : (Fin n → Bool) → Set ℝ) (hI : ∀ x, MeasurableSet (I x))
    (hiff : ∀ u x, stopsAt (factory S) n c (u, x) ↔ u ∈ I x) :
    stopMass (factory S) p n c = ∑ x, ENNReal.ofReal (wt p x) * volume (I x ∩ Set.Ico 0 1) := by
  rw [← prod_measure hp I hI]
  unfold stopMass
  congr 1
  ext ⟨u, x⟩
  exact hiff u x

lemma vol_Ico {α β : ℝ} (h0 : 0 ≤ α) (h1 : β ≤ 1) :
    volume (Set.Ico α β ∩ Set.Ico 0 1) = ENNReal.ofReal (β - α) := by
  rw [Set.inter_eq_left.2]
  · simp
  · intro u hu; exact ⟨h0.trans hu.1, hu.2.trans_le h1⟩

lemma sum_ofReal {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (d : (Fin n → Bool) → ℝ)
    (hd : ∀ x, 0 ≤ d x) :
    ∑ x, ENNReal.ofReal (wt p x) * ENNReal.ofReal (d x) = ENNReal.ofReal (E p n d) := by
  rw [E, ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (wt_nonneg hp x)).symm
  · intro x _; exact mul_nonneg (wt_nonneg hp x) (hd x)

/-- real stopping masses -/
def dT (S : PathSandwich a b f) (p : ℝ) : ℕ → ℝ
  | 0 => E p 0 (S.L 0)
  | m+1 => E p (m+1) (S.L (m+1)) - E p m (S.L m)
def dF (S : PathSandwich a b f) (p : ℝ) : ℕ → ℝ
  | 0 => 1 - E p 0 (S.M 0)
  | m+1 => E p m (S.M m) - E p (m+1) (S.M (m+1))

lemma stopMass_true (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    stopMass (factory S) p n true = ENNReal.ofReal (dT S p n) := by
  cases n with
  | zero =>
    rw [stopMass_eq S hp 0 true (fun x => Set.Iio (S.L 0 x)) (fun _ => measurableSet_Iio)]
    · simp only [dT]
      rw [← sum_ofReal hp _ (S.L_nonneg 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.inter_comm, Set.Ico_inter_Iio, min_eq_right
        ((S.L_le_M 0 x).trans (S.M_le_one 0 x)), Real.volume_Ico, sub_zero]
    · intro u x
      exact stops_zero_true S u x
  | succ m =>
    rw [stopMass_eq S hp (m+1) true (fun x => Set.Ico (S.L m (Fin.init x)) (S.L (m+1) x))
      (fun _ => measurableSet_Ico)]
    · simp only [dT]
      rw [← marginal p m (S.L m)]
      have : E p (m+1) (S.L (m+1)) - ∑ x : Fin (m+1) → Bool, wt p x * S.L m (Fin.init x)
          = E p (m+1) (fun x => S.L (m+1) x - S.L m (Fin.init x)) := by
        simp [E, mul_sub, Finset.sum_sub_distrib]
      rw [this, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.L_mono m x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vol_Ico (S.L_nonneg _ _) ((S.L_le_M _ x).trans (S.M_le_one _ x))]
    · intro u x
      exact stops_succ_true S m u x


lemma stopMass_false (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    stopMass (factory S) p n false = ENNReal.ofReal (dF S p n) := by
  cases n with
  | zero =>
    rw [stopMass_eq S hp 0 false (fun x => Set.Ici (S.M 0 x)) (fun _ => measurableSet_Ici)]
    · simp only [dF]
      have hE : 1 - E p 0 (S.M 0) = E p 0 (fun x => 1 - S.M 0 x) := by simp [E, wt]
      rw [hE, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.M_le_one 0 x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : Set.Ici (S.M 0 x) ∩ Set.Ico 0 1 = Set.Ico (S.M 0 x) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        have := (S.L_nonneg 0 x).trans (S.L_le_M 0 x)
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
      rw [hx, Real.volume_Ico]
    · intro u x
      exact stops_zero_false S u x
  | succ m =>
    rw [stopMass_eq S hp (m+1) false (fun x => Set.Ico (S.M (m+1) x) (S.M m (Fin.init x)))
      (fun _ => measurableSet_Ico)]
    · simp only [dF]
      rw [← marginal p m (S.M m)]
      have : ∑ x : Fin (m+1) → Bool, wt p x * S.M m (Fin.init x) - E p (m+1) (S.M (m+1))
          = E p (m+1) (fun x => S.M m (Fin.init x) - S.M (m+1) x) := by
        simp [E, mul_sub, Finset.sum_sub_distrib]
      rw [this, ← sum_ofReal hp _ (fun x => sub_nonneg.2 (S.M_anti m x))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [vol_Ico ((S.L_nonneg _ _).trans (S.L_le_M _ x)) (S.M_le_one _ _)]
    · intro u x
      exact stops_succ_false S m u x

lemma E_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n : ℕ} {φ : (Fin n → Bool) → ℝ}
    (h : ∀ x, 0 ≤ φ x) : 0 ≤ E p n φ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp x) (h x)

lemma E_sub (p : ℝ) (n : ℕ) (φ ψ : (Fin n → Bool) → ℝ) :
    E p n (fun x => φ x - ψ x) = E p n φ - E p n ψ := by
  simp [E, mul_sub, Finset.sum_sub_distrib]

lemma dT_nonneg (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ dT S p n := by
  cases n with
  | zero => exact E_nonneg hp (S.L_nonneg 0)
  | succ m =>
    simp only [dT]
    rw [← marginal p m (S.L m)]
    have : E p (m+1) (S.L (m+1)) - ∑ x : Fin (m+1) → Bool, wt p x * S.L m (Fin.init x)
        = E p (m+1) (fun x => S.L (m+1) x - S.L m (Fin.init x)) := by
      simp [E, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact E_nonneg hp fun x => sub_nonneg.2 (S.L_mono m x)

lemma dF_nonneg (S : PathSandwich a b f) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ dF S p n := by
  cases n with
  | zero =>
    simp only [dF]
    have hE : 1 - E p 0 (S.M 0) = E p 0 (fun x => 1 - S.M 0 x) := by simp [E, wt]
    rw [hE]; exact E_nonneg hp fun x => sub_nonneg.2 (S.M_le_one 0 x)
  | succ m =>
    simp only [dF]
    rw [← marginal p m (S.M m)]
    have : ∑ x : Fin (m+1) → Bool, wt p x * S.M m (Fin.init x) - E p (m+1) (S.M (m+1))
        = E p (m+1) (fun x => S.M m (Fin.init x) - S.M (m+1) x) := by
      simp [E, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact E_nonneg hp fun x => sub_nonneg.2 (S.M_anti m x)

lemma sum_dT (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), dT S p n = E p N (S.L N) := by
  induction N with
  | zero => simp [dT]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [dT]; ring

lemma sum_dTF (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), (dF S p n + dT S p n) = 1 - E p N (fun x => S.M N x - S.L N x) := by
  rw [E_sub]
  induction N with
  | zero => simp [dT, dF]; ring
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [dT, dF]; ring

lemma sum_cost (S : PathSandwich a b f) (p : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), (n:ℝ) * (dF S p n + dT S p n) =
      ∑ n ∈ Finset.range N, E p n (fun x => S.M n x - S.L n x)
        - N * E p N (fun x => S.M N x - S.L N x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [dT, dF, E_sub]
    push_cast; ring

theorem factory_spec (S : PathSandwich a b f) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∀ p ∈ Set.Icc a b, factoryTerminates (factory S) p ∧
      factoryTrue (factory S) p = ENNReal.ofReal (f p) ∧
      factoryCost (factory S) p ≤ ENNReal.ofReal S.C := by
  intro p hpab
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨ha0.trans hpab.1, hpab.2.trans hb1⟩
  set G : ℕ → ℝ := fun n => E p n (fun x => S.M n x - S.L n x) with hG
  have hG0 : ∀ n, 0 ≤ G n := fun n => E_nonneg hp fun x => sub_nonneg.2 (S.L_le_M n x)
  have hGs : Summable G := summable_of_sum_range_le hG0 (S.summ p hpab)
  have hGt : Filter.Tendsto G Filter.atTop (nhds 0) := hGs.tendsto_atTop_zero
  have hC0 : 0 ≤ S.C := (hG0 0).trans (by simpa using S.summ p hpab 1)
  have hℓ : Filter.Tendsto (fun N => E p N (S.L N)) Filter.atTop (nhds (f p)) := by
    have h1 : Filter.Tendsto (fun N => f p - G N) Filter.atTop (nhds (f p)) := by
      simpa using hGt.const_sub (f p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_)
      (fun N => S.low p hpab N)
    have := S.upp p hpab N
    simp only [hG, E_sub]; linarith
  have hsT : HasSum (dT S p) (f p) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (dT_nonneg S hp)]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa only [sum_dT] using hℓ
  have hsTF : HasSum (fun n => dF S p n + dT S p n) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))]
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp only [sum_dTF]
    simpa using hGt.const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · unfold factoryTerminates
    simp only [stopMass_true S hp, stopMass_false S hp]
    simp_rw [← ENNReal.ofReal_add (dF_nonneg S hp _) (dT_nonneg S hp _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))
      hsTF.summable, hsTF.tsum_eq, ENNReal.ofReal_one]
  · unfold factoryTrue
    simp only [stopMass_true S hp]
    rw [← ENNReal.ofReal_tsum_of_nonneg (dT_nonneg S hp) hsT.summable, hsT.tsum_eq]
  · unfold factoryCost
    simp only [stopMass_true S hp, stopMass_false S hp]
    have hnn : ∀ n : ℕ, 0 ≤ (n:ℝ) * (dF S p n + dT S p n) := fun n =>
      mul_nonneg n.cast_nonneg (add_nonneg (dF_nonneg S hp n) (dT_nonneg S hp n))
    have he : ∀ n : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal (dF S p n) + ENNReal.ofReal (dT S p n))
        = ENNReal.ofReal ((n:ℝ) * (dF S p n + dT S p n)) := by
      intro n
      rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (dF_nonneg S hp _) (dT_nonneg S hp _)]
    simp_rw [he]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hnn n)]
    refine ENNReal.ofReal_le_ofReal ?_
    cases N with
    | zero => simpa using hC0
    | succ K =>
      rw [sum_cost]
      have := S.summ p hpab K
      have := mul_nonneg (K.cast_nonneg : (0:ℝ) ≤ K) (hG0 K)
      simp only [hG] at *
      linarith


/-! ## Bernstein-coefficient sandwiches (Nacu–Peres form) -/

/-- number of heads -/
def cnt {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, (if x i then 1 else 0)

lemma cnt_snoc {n : ℕ} (y : Fin n → Bool) (c : Bool) :
    cnt (Fin.snoc (α := fun _ => Bool) y c) = cnt y + (if c then 1 else 0) := by
  rw [cnt, cnt, Fin.sum_univ_castSucc]
  simp

lemma cnt_le {n : ℕ} (x : Fin n → Bool) : cnt x ≤ n := by
  unfold cnt
  calc ∑ i, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = n := by simp

lemma wt_eq (p : ℝ) {n : ℕ} (x : Fin n → Bool) :
    wt p x = p ^ (cnt x) * (1 - p) ^ (n - cnt x) := by
  induction n with
  | zero => simp [wt, cnt]
  | succ n ih =>
    have hx : x = Fin.snoc (α := fun _ => Bool) (Fin.init x) (x (Fin.last n)) :=
      (Fin.snoc_init_self x).symm
    have hw : wt p x = wt p (Fin.init x) * (if x (Fin.last n) then p else 1 - p) := by
      rw [wt, Fin.prod_univ_castSucc]; rfl
    rw [hw, ih, hx, cnt_snoc, ← hx]
    have hc := cnt_le (Fin.init x)
    cases x (Fin.last n)
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [show n + 1 - cnt (Fin.init x) = (n - cnt (Fin.init x)) + 1 by omega, pow_succ]; ring
    · simp only [if_true]
      rw [show n + 1 - (cnt (Fin.init x) + 1) = n - cnt (Fin.init x) by omega, pow_succ]; ring

/-- class sum -/
def SC (n : ℕ) (φ : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ := ∑ x, if cnt x = k then φ x else 0

lemma E_eq_SC (p : ℝ) (n : ℕ) (φ : (Fin n → Bool) → ℝ) :
    E p n φ = ∑ k ∈ Finset.range (n+1), p ^ k * (1 - p) ^ (n - k) * SC n φ k := by
  simp only [E, SC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (cnt x)]
  · simp [wt_eq]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (cnt_le x))) h

lemma SC_succ (n : ℕ) (φ : (Fin (n+1) → Bool) → ℝ) (k : ℕ) :
    SC (n+1) φ k = (∑ y : Fin n → Bool,
        if cnt y + 1 = k then φ (Fin.snoc (α := fun _ => Bool) y true) else 0) +
      ∑ y : Fin n → Bool, if cnt y = k then φ (Fin.snoc (α := fun _ => Bool) y false) else 0 := by
  rw [SC, ← (Fin.snocEquiv (fun _ => Bool)).sum_comp]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => ?_ <;> simp [cnt_snoc]

lemma SC_shift (n : ℕ) (φ : (Fin n → Bool) → ℝ) (k : ℕ) :
    (∑ y : Fin n → Bool, if cnt y + 1 = k then φ y else 0) =
      if k = 0 then 0 else SC n φ (k - 1) := by
  split_ifs with hk
  · subst hk; simp
  · simp only [SC]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1; apply propext; omega


/-- Bernstein polynomial with coefficients `c` of degree `n` at `p`. -/
def bern (n : ℕ) (c : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), c k * (n.choose k) * p ^ k * (1 - p) ^ (n - k)

/-- Nacu–Peres-type sandwich: Bernstein coefficients `A n k ≤ B n k` of lower/upper
polynomials of degree `n`, consistent under degree elevation `n → n+1`. -/
structure CoeffSandwich (a b : ℝ) (f : ℝ → ℝ) where
  A : ℕ → ℕ → ℝ
  B : ℕ → ℕ → ℝ
  C : ℝ
  A_nonneg : ∀ n k, 0 ≤ A n k
  A_le_B : ∀ n k, A n k ≤ B n k
  B_le_one : ∀ n k, B n k ≤ 1
  A_cons : ∀ n k : ℕ, k ≤ n + 1 →
    (k:ℝ) * A n (k-1) + ((n+1-k : ℕ):ℝ) * A n k ≤ ((n:ℝ)+1) * A (n+1) k
  B_cons : ∀ n k : ℕ, k ≤ n + 1 →
    ((n:ℝ)+1) * B (n+1) k ≤ (k:ℝ) * B n (k-1) + ((n+1-k : ℕ):ℝ) * B n k
  low : ∀ p ∈ Set.Icc a b, ∀ n, bern n (A n) p ≤ f p
  upp : ∀ p ∈ Set.Icc a b, ∀ n, f p ≤ bern n (B n) p
  summ : ∀ p ∈ Set.Icc a b, ∀ N,
    ∑ n ∈ Finset.range N, (bern n (B n) p - bern n (A n) p) ≤ C

/-- degree elevation average -/
def elev (c : ℕ → ℝ) (n k : ℕ) : ℝ := ((k:ℝ) * c (k-1) + ((n+1-k : ℕ):ℝ) * c k) / ((n:ℝ)+1)

def rr (T : CoeffSandwich a b f) (n k : ℕ) : ℝ :=
  if elev (T.B n) n k = elev (T.A n) n k then 0
  else (T.A (n+1) k - elev (T.A n) n k) / (elev (T.B n) n k - elev (T.A n) n k)
def ss (T : CoeffSandwich a b f) (n k : ℕ) : ℝ :=
  if elev (T.B n) n k = elev (T.A n) n k then 0
  else (elev (T.B n) n k - T.B (n+1) k) / (elev (T.B n) n k - elev (T.A n) n k)

def LM (T : CoeffSandwich a b f) : (n : ℕ) → (Fin n → Bool) → ℝ × ℝ
  | 0, _ => (T.A 0 0, T.B 0 0)
  | n+1, x =>
    let q := LM T n (Fin.init x)
    (q.1 + rr T n (cnt x) * (q.2 - q.1), q.2 - ss T n (cnt x) * (q.2 - q.1))

lemma elev_le (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.A n) n k ≤ T.A (n+1) k ∧ T.A (n+1) k ≤ T.B (n+1) k ∧
      T.B (n+1) k ≤ elev (T.B n) n k := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  refine ⟨?_, T.A_le_B _ _, ?_⟩
  · rw [elev, div_le_iff₀ hn]; linarith [T.A_cons n k hk]
  · rw [elev, le_div_iff₀ hn]; linarith [T.B_cons n k hk]

lemma rr_ss (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    0 ≤ rr T n k ∧ 0 ≤ ss T n k ∧ rr T n k + ss T n k ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold rr ss
  split_ifs with h
  · simp
  · have hpos : 0 < elev (T.B n) n k - elev (T.A n) n k := by
      rcases (show elev (T.A n) n k ≤ elev (T.B n) n k by linarith).lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm h
    refine ⟨div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le, ?_⟩
    rw [← add_div, div_le_one hpos]; linarith

lemma LM_bounds (T : CoeffSandwich a b f) (n : ℕ) (x : Fin n → Bool) :
    0 ≤ (LM T n x).1 ∧ (LM T n x).1 ≤ (LM T n x).2 ∧ (LM T n x).2 ≤ 1 := by
  induction n with
  | zero => exact ⟨T.A_nonneg 0 0, T.A_le_B 0 0, T.B_le_one 0 0⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    set L := (LM T n (Fin.init x)).1
    set M := (LM T n (Fin.init x)).2
    have hg : 0 ≤ M - L := by linarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩


lemma rr_eq (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.A n) n k + rr T n k * (elev (T.B n) n k - elev (T.A n) n k) = T.A (n+1) k := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold rr
  split_ifs with h
  · rw [h] at h3; linarith
  · have : elev (T.B n) n k - elev (T.A n) n k ≠ 0 := sub_ne_zero.2 h
    field_simp; ring

lemma ss_eq (T : CoeffSandwich a b f) (n k : ℕ) (hk : k ≤ n + 1) :
    elev (T.B n) n k - ss T n k * (elev (T.B n) n k - elev (T.A n) n k) = T.B (n+1) k := by
  obtain ⟨h1, h2, h3⟩ := elev_le T n k hk
  unfold ss
  split_ifs with h
  · rw [h] at h3 ⊢; linarith
  · have : elev (T.B n) n k - elev (T.A n) n k ≠ 0 := sub_ne_zero.2 h
    field_simp; ring

lemma PA (c : ℕ → ℝ) (n k : ℕ) :
    (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * c (k-1)) + ((n.choose k : ℕ) : ℝ) * c k
      = (((n+1).choose k : ℕ) : ℝ) * elev c n k := by
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  unfold elev
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; field_simp
  · rw [if_neg hk.ne']
    have e1 : ((n + 1 : ℕ) : ℝ) * (n.choose (k-1) : ℕ) = (((n+1).choose k : ℕ) : ℝ) * k := by
      have := Nat.add_one_mul_choose_eq n (k-1)
      rw [Nat.sub_add_cancel hk] at this
      exact_mod_cast this
    have e2 : ((n.choose k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)
        = (((n+1).choose k : ℕ) : ℝ) * ((n + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    push_cast at e1 e2
    field_simp
    linear_combination c (k-1) * e1 + c k * e2

lemma split_ite (P : Prop) [Decidable P] (α β L M : ℝ) :
    (if P then α * L + β * M else 0) = α * (if P then L else 0) + β * (if P then M else 0) := by
  split_ifs <;> ring

lemma LM_class (T : CoeffSandwich a b f) (n : ℕ) : ∀ k,
    SC n (fun x => (LM T n x).1) k = ((n.choose k : ℕ) : ℝ) * T.A n k ∧
    SC n (fun x => (LM T n x).2) k = ((n.choose k : ℕ) : ℝ) * T.B n k := by
  induction n with
  | zero =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [SC, cnt, LM]
    · simp only [SC, cnt, Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_eq_zero_of_lt hk]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, CharP.cast_eq_zero, zero_mul]
      simp
      exact ⟨fun h => (hk.ne h).elim, fun h => (hk.ne h).elim⟩
  | succ n ih =>
    intro k
    have key : ∀ (c : Bool) (y : Fin n → Bool),
        LM T (n+1) (Fin.snoc (α := fun _ => Bool) y c) =
          ((1 - rr T n (cnt y + if c then 1 else 0)) * (LM T n y).1
              + rr T n (cnt y + if c then 1 else 0) * (LM T n y).2,
           ss T n (cnt y + if c then 1 else 0) * (LM T n y).1
              + (1 - ss T n (cnt y + if c then 1 else 0)) * (LM T n y).2) := by
      intro c y
      simp only [LM, Fin.init_snoc, cnt_snoc]
      ext <;> simp only <;> ring
    have S1 : ∀ (sel : ℝ × ℝ → ℝ),
        (∑ y : Fin n → Bool, if cnt y + 1 = k then sel (LM T (n+1)
            (Fin.snoc (α := fun _ => Bool) y true)) else 0) =
        ∑ y : Fin n → Bool, if cnt y + 1 = k then sel
          ((1 - rr T n k) * (LM T n y).1 + rr T n k * (LM T n y).2,
           ss T n k * (LM T n y).1 + (1 - ss T n k) * (LM T n y).2) else 0 := by
      intro sel
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [key]; simp only [if_true, h]
      · rfl
    have S0 : ∀ (sel : ℝ × ℝ → ℝ),
        (∑ y : Fin n → Bool, if cnt y = k then sel (LM T (n+1)
            (Fin.snoc (α := fun _ => Bool) y false)) else 0) =
        ∑ y : Fin n → Bool, if cnt y = k then sel
          ((1 - rr T n k) * (LM T n y).1 + rr T n k * (LM T n y).2,
           ss T n k * (LM T n y).1 + (1 - ss T n k) * (LM T n y).2) else 0 := by
      intro sel
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [key]; simp only [Bool.false_eq_true, if_false, add_zero, h]
      · rfl
    have hsh : ∀ φ : (Fin n → Bool) → ℝ,
        (∑ y : Fin n → Bool, if cnt y + 1 = k then φ y else 0) =
          if k = 0 then 0 else SC n φ (k - 1) := fun φ => SC_shift n φ k
    have hL1 := hsh (fun y => (LM T n y).1)
    have hM1 := hsh (fun y => (LM T n y).2)
    have hL0 : SC n (fun y => (LM T n y).1) k = _ := (ih k).1
    have hM0 : SC n (fun y => (LM T n y).2) k = _ := (ih k).2
    have hPA := PA (T.A n) n k
    have hPB := PA (T.B n) n k
    have hL1' : (if k = 0 then 0 else SC n (fun y => (LM T n y).1) (k - 1))
        = (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * T.A n (k-1)) := by
      split_ifs
      · rfl
      · exact (ih (k-1)).1
    have hM1' : (if k = 0 then 0 else SC n (fun y => (LM T n y).2) (k - 1))
        = (if k = 0 then 0 else ((n.choose (k-1) : ℕ) : ℝ) * T.B n (k-1)) := by
      split_ifs
      · rfl
      · exact (ih (k-1)).2
    have eL : (∑ i : Fin n → Bool, if cnt i = k then (LM T n i).1 else 0)
        = ((n.choose k : ℕ) : ℝ) * T.A n k := (ih k).1
    have eM : (∑ i : Fin n → Bool, if cnt i = k then (LM T n i).2 else 0)
        = ((n.choose k : ℕ) : ℝ) * T.B n k := (ih k).2
    constructor
    · rw [SC_succ, S1 Prod.fst, S0 Prod.fst]
      simp only [split_ite, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL1, hM1, hL1', hM1', eL, eM]
      rcases le_or_gt k (n+1) with hk | hk
      · rw [← rr_eq T n k hk]
        linear_combination (1 - rr T n k) * hPA + rr T n k * hPB
      · have hC : (((n+1).choose k : ℕ) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt hk]; simp
        linear_combination (1 - rr T n k) * hPA + rr T n k * hPB +
          ((1 - rr T n k) * elev (T.A n) n k + rr T n k * elev (T.B n) n k - T.A (n+1) k) * hC
    · rw [SC_succ, S1 Prod.snd, S0 Prod.snd]
      simp only [split_ite, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL1, hM1, hL1', hM1', eL, eM]
      rcases le_or_gt k (n+1) with hk | hk
      · rw [← ss_eq T n k hk]
        linear_combination ss T n k * hPA + (1 - ss T n k) * hPB
      · have hC : (((n+1).choose k : ℕ) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt hk]; simp
        linear_combination ss T n k * hPA + (1 - ss T n k) * hPB +
          (ss T n k * elev (T.A n) n k + (1 - ss T n k) * elev (T.B n) n k - T.B (n+1) k) * hC


lemma E_LM (T : CoeffSandwich a b f) (p : ℝ) (n : ℕ) :
    E p n (fun x => (LM T n x).1) = bern n (T.A n) p ∧
    E p n (fun x => (LM T n x).2) = bern n (T.B n) p := by
  constructor <;>
  · rw [E_eq_SC, bern]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [(LM_class T n k).1, (LM_class T n k).2]
    ring

def toPath (T : CoeffSandwich a b f) : PathSandwich a b f where
  L n x := (LM T n x).1
  M n x := (LM T n x).2
  C := T.C
  L_nonneg n x := (LM_bounds T n x).1
  L_le_M n x := (LM_bounds T n x).2.1
  M_le_one n x := (LM_bounds T n x).2.2
  L_mono n x := by
    obtain ⟨h1, h2, h3⟩ := LM_bounds T n (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    nlinarith
  M_anti n x := by
    obtain ⟨h1, h2, h3⟩ := LM_bounds T n (Fin.init x)
    obtain ⟨r0, s0, rs⟩ := rr_ss T n (cnt x) (cnt_le x)
    simp only [LM]
    nlinarith
  low p hp n := by rw [(E_LM T p n).1]; exact T.low p hp n
  upp p hp n := by rw [(E_LM T p n).2]; exact T.upp p hp n
  summ p hp N := by
    simp_rw [E_sub, (E_LM T p _).1, (E_LM T p _).2]
    exact T.summ p hp N

/-- **Reduction (Nacu–Peres, Theorem 1 direction "sandwich ⇒ simulation")**: a consistent
Bernstein sandwich with summable gaps yields a Bernoulli factory with bounded expected cost. -/
theorem factory_of_coeffSandwich (T : CoeffSandwich a b f) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧ ∀ p ∈ Set.Icc a b,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
      factoryCost F p ≤ ENNReal.ofReal Cf := by
  refine ⟨factory (toPath T), max T.C 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := factory_spec (toPath T) ha0 hb1 p hp
  exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩


theorem factory_of_path (S : PathSandwich a b f) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∃ (F : CoinFactory) (Cf : ℝ), ∀ p ∈ Set.Icc a b,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
      factoryCost F p ≤ ENNReal.ofReal Cf :=
  ⟨factory S, S.C, factory_spec S ha0 hb1⟩

end AuxAF


namespace AuxNP

/-- `f` can be simulated on `S` by one factory with uniformly bounded expected cost. -/
def Sim (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
    factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
    factoryCost F p ≤ ENNReal.ofReal C

lemma Sim.mono {S T : Set ℝ} {f : ℝ → ℝ} (h : Sim T f) (hST : S ⊆ T) : Sim S f := by
  obtain ⟨F, C, hF⟩ := h
  exact ⟨F, C, fun p hp => hF p (hST hp)⟩

lemma Sim.congr {S : Set ℝ} {f g : ℝ → ℝ} (h : Sim S f) (hfg : ∀ p ∈ S, f p = g p) : Sim S g := by
  obtain ⟨F, C, hF⟩ := h
  exact ⟨F, C, fun p hp => by rw [← hfg p hp]; exact hF p hp⟩

instance coinLaw_finite (p : ℝ) : IsFiniteMeasure (coinLaw p) := ⟨by simp [coinLaw]⟩

instance msc_sum : MeasurableSingletonClass (Unit ⊕ Bool) :=
  ⟨fun x => by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

lemma measurableSet_stopsAt (F : CoinFactory) (n : ℕ) (b : Bool) :
    MeasurableSet {h : F.Seed × (Fin n → Bool) | stopsAt F n b h} := by
  unfold stopsAt
  refine MeasurableSet.inter ?_ ?_
  · exact F.measurable_decision n (measurableSet_singleton _)
  · have : MeasurableSet (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) := by
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      have hm : Measurable fun h : F.Seed × (Fin n → Bool) =>
          (h.1, fun i : Fin j => h.2 ⟨i, lt_trans i.isLt hj⟩) :=
        measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply _).comp measurable_snd)
      exact (F.measurable_decision j).comp hm (measurableSet_singleton _)
    have e : (⋂ j, ⋂ (hj : j < n), {h : F.Seed × (Fin n → Bool) |
          F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩) = Sum.inl ()}) =
        {h | ∀ j (hj : j < n), F.decision j (h.1, fun i => h.2 ⟨i, lt_trans i.isLt hj⟩)
          = Sum.inl ()} := by
      ext h; simp [Set.mem_iInter]
    rw [e] at this
    exact this

/-! ### Proposition 13 (constants) -/

abbrev constFactory (c : ℝ) : CoinFactory where
  Seed := ℝ
  seedMS := inferInstance
  seedLaw := volume.restrict (Set.Ico (0:ℝ) 1)
  seed_probability := ⟨by simp⟩
  decision _ h := if h.1 < c then Sum.inr true else Sum.inr false
  measurable_decision n := by
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const

lemma const_stops (c : ℝ) (n : ℕ) (b : Bool) (h : ℝ × (Fin n → Bool)) :
    stopsAt (constFactory c) n b h ↔ n = 0 ∧ (b = decide (h.1 < c)) := by
  unfold stopsAt
  cases n with
  | zero =>
    simp only [constFactory, true_and, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    split_ifs with h1 <;> simp [h1]
  | succ m =>
    simp only [Nat.add_one_ne_zero, false_and, iff_false, not_and]
    intro _ hall
    have := hall 0 (by omega)
    revert this
    split_ifs <;> simp


lemma const_stopMass_succ (c p : ℝ) (m : ℕ) (b : Bool) :
    stopMass (constFactory c) p (m+1) b = 0 := by
  unfold stopMass
  convert measure_empty (μ := ((constFactory c).seedLaw.prod
    (Measure.pi fun _ : Fin (m+1) => coinLaw p)))
  ext h
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rw [const_stops]; omega

lemma const_stopMass_zero (c p : ℝ) (b : Bool) :
    stopMass (constFactory c) p 0 b =
      volume ({u : ℝ | b = decide (u < c)} ∩ Set.Ico 0 1) := by
  unfold stopMass
  have : {h : (constFactory c).Seed × (Fin 0 → Bool) | stopsAt (constFactory c) 0 b h} =
      ({u : ℝ | b = decide (u < c)}) ×ˢ Set.univ := by
    ext h; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [const_stops]; simp
  rw [this, Measure.prod_prod]
  have hm : MeasurableSet {u : ℝ | b = decide (u < c)} := by
    cases b
    · simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt]; exact measurableSet_Ici
    · simp only [Bool.true_eq, decide_eq_true_eq]; exact measurableSet_Iio
  simp only [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact Measure.restrict_apply hm

/-- **NP Proposition 13** (constants; with auxiliary randomness no flips are needed). -/
theorem sim_const (S : Set ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Sim S (fun _ => c) := by
  refine ⟨constFactory c, 0, fun p _ => ?_⟩
  have hT : stopMass (constFactory c) p 0 true = ENNReal.ofReal c := by
    rw [const_stopMass_zero]
    have : {u : ℝ | true = decide (u < c)} ∩ Set.Ico 0 1 = Set.Ico 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Bool.true_eq,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
    rw [this, Real.volume_Ico, sub_zero]
  have hF : stopMass (constFactory c) p 0 false = ENNReal.ofReal (1 - c) := by
    rw [const_stopMass_zero]
    have : {u : ℝ | false = decide (u < c)} ∩ Set.Ico 0 1 = Set.Ico c 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico, Bool.false_eq,
        decide_eq_false_iff_not, not_lt]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [this, Real.volume_Ico]
  refine ⟨?_, ?_, ?_⟩
  · unfold factoryTerminates
    rw [tsum_eq_single 0]
    · rw [hT, hF, ← ENNReal.ofReal_add (by linarith) hc0]; simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [const_stopMass_succ]
  · unfold factoryTrue
    rw [tsum_eq_single 0, hT]
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [const_stopMass_succ]
  · unfold factoryCost
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [const_stopMass_succ]


/-! ### Complement `1 - f` (swap the output) -/

abbrev complFactory (F : CoinFactory) : CoinFactory :=
  { F with
    decision := fun n h => Sum.map id (fun b => !b) (F.decision n h)
    measurable_decision := fun n =>
      (measurable_of_countable (Sum.map id (fun b : Bool => !b))).comp (F.measurable_decision n) }

lemma compl_stops (F : CoinFactory) (n : ℕ) (b : Bool) (h : F.Seed × (Fin n → Bool)) :
    stopsAt (complFactory F) n b h ↔ stopsAt F n (!b) h := by
  unfold stopsAt
  have e1 : ∀ (d : Unit ⊕ Bool), Sum.map id (fun b => !b) d = Sum.inl () ↔ d = Sum.inl () := by
    intro d; cases d <;> simp
  have e2 : ∀ (d : Unit ⊕ Bool), Sum.map id (fun b => !b) d = Sum.inr b ↔ d = Sum.inr (!b) := by
    intro d; cases d <;> simp [Bool.not_eq_eq_eq_not]
  simp only [e1, e2]

lemma compl_stopMass (F : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (complFactory F) p n b = stopMass F p n (!b) := by
  unfold stopMass
  congr 1
  ext h
  exact compl_stops F n b h

theorem sim_compl {S : Set ℝ} {f : ℝ → ℝ} (h : Sim S f) (hf0 : ∀ p ∈ S, 0 ≤ f p) :
    Sim S (fun p => 1 - f p) := by
  obtain ⟨F, C, hF⟩ := h
  refine ⟨complFactory F, C, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF p hp
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [compl_stopMass, Bool.not_false, Bool.not_true]
  refine ⟨by simpa only [add_comm] using h1, ?_, by simpa only [add_comm] using h3⟩
  rw [ENNReal.tsum_add, h2] at h1
  rw [ENNReal.ofReal_sub _ (hf0 p hp), ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1

/-! ### Reflection `f (1 - p)` (swap heads and tails of the input coin) -/

abbrev reflFactory (F : CoinFactory) : CoinFactory :=
  { F with
    decision := fun n h => F.decision n (h.1, fun i => !(h.2 i))
    measurable_decision := fun n =>
      (F.measurable_decision n).comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        (measurable_of_countable (fun b : Bool => !b)).comp
          ((measurable_pi_apply i).comp measurable_snd))) }

lemma pi_coin_map_not (p : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => coinLaw p).map (fun x i => !(x i)) =
      Measure.pi fun _ : Fin n => coinLaw (1 - p) := by
  have hm : Measurable (fun (x : Fin n → Bool) (i : Fin n) => !(x i)) :=
    measurable_of_countable _
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x)]
  have : (fun (x : Fin n → Bool) (i : Fin n) => !(x i)) ⁻¹' {x} = {fun i => !(x i)} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  rw [this, Measure.pi_singleton, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp [coinLaw]

lemma refl_stopMass (F : CoinFactory) (p : ℝ) (n : ℕ) (b : Bool) :
    stopMass (reflFactory F) p n b = stopMass F (1 - p) n b := by
  have : IsProbabilityMeasure F.seedLaw := F.seed_probability
  unfold stopMass
  have hm : Measurable (Prod.map (id : F.Seed → F.Seed) (fun (x : Fin n → Bool) i => !(x i))) :=
    measurable_id.prodMap (measurable_of_countable _)
  have hE := measurableSet_stopsAt F n b
  rw [← pi_coin_map_not p, ← Measure.map_id (μ := F.seedLaw),
    Measure.map_prod_map _ _ measurable_id (measurable_of_countable _),
    Measure.map_apply hm hE, Measure.map_id]
  rfl

theorem sim_refl {S T : Set ℝ} {f : ℝ → ℝ} (h : Sim T f)
    (hST : ∀ p ∈ S, 1 - p ∈ T) : Sim S (fun p => f (1 - p)) := by
  obtain ⟨F, C, hF⟩ := h
  refine ⟨reflFactory F, C, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF (1 - p) (hST p hp)
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [refl_stopMass F p]
  exact ⟨h1, h2, h3⟩


/-! ### Mixtures `λ f + (1-λ) g` (choose a factory with an auxiliary `λ`-coin) -/

abbrev mixFactory (lam : ℝ) (F G : CoinFactory) : CoinFactory where
  Seed := ℝ × F.Seed × G.Seed
  seedMS := inferInstance
  seedLaw := (volume.restrict (Set.Ico (0:ℝ) 1)).prod (F.seedLaw.prod G.seedLaw)
  seed_probability := by
    have := F.seed_probability; have := G.seed_probability
    have : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩
    infer_instance
  decision n h := if h.1.1 < lam then F.decision n (h.1.2.1, h.2) else G.decision n (h.1.2.2, h.2)
  measurable_decision n := by
    refine Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
      ((F.measurable_decision n).comp ?_) ((G.measurable_decision n).comp ?_)
    · exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    · exact (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd

lemma mix_stops (lam : ℝ) (F G : CoinFactory) (n : ℕ) (b : Bool)
    (h : (mixFactory lam F G).Seed × (Fin n → Bool)) :
    stopsAt (mixFactory lam F G) n b h ↔
      (h.1.1 < lam ∧ stopsAt F n b (h.1.2.1, h.2)) ∨
        (¬ h.1.1 < lam ∧ stopsAt G n b (h.1.2.2, h.2)) := by
  unfold stopsAt
  by_cases hl : h.1.1 < lam <;> simp [hl]

lemma mix_stopMass (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (F G : CoinFactory) (p : ℝ)
    (n : ℕ) (b : Bool) :
    stopMass (mixFactory lam F G) p n b =
      ENNReal.ofReal lam * stopMass F p n b + ENNReal.ofReal (1 - lam) * stopMass G p n b := by
  have := F.seed_probability; have := G.seed_probability
  set ν := Measure.pi fun _ : Fin n => coinLaw p
  have hA := measurableSet_stopsAt F n b
  have hB := measurableSet_stopsAt G n b
  have hE := measurableSet_stopsAt (mixFactory lam F G) n b
  unfold stopMass
  rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hA, Measure.prod_apply_symm hB,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hA),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hB),
    ← lintegral_add_left ((measurable_measure_prodMk_right hA).const_mul _)]
  refine lintegral_congr fun x => ?_
  set A := (fun s => (s, x)) ⁻¹' {h : F.Seed × (Fin n → Bool) | stopsAt F n b h}
  set B := (fun s => (s, x)) ⁻¹' {h : G.Seed × (Fin n → Bool) | stopsAt G n b h}
  have hAm : MeasurableSet A := measurable_prodMk_right hA
  have hBm : MeasurableSet B := measurable_prodMk_right hB
  have hset : (fun s => (s, x)) ⁻¹' {h : (mixFactory lam F G).Seed × (Fin n → Bool) |
      stopsAt (mixFactory lam F G) n b h} =
      (Set.Iio lam ×ˢ (A ×ˢ Set.univ)) ∪ (Set.Ici lam ×ˢ (Set.univ ×ˢ B)) := by
    ext ⟨u, sf, sg⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_prod, Set.mem_Iio,
      Set.mem_Ici, Set.mem_univ, and_true, true_and, A, B]
    rw [mix_stops]
    simp only [not_lt]
  rw [hset, measure_union, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]
  · simp only [measure_univ, mul_one, one_mul]
    rw [Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Ici]
    have e1 : Set.Iio lam ∩ Set.Ico 0 1 = Set.Ico 0 lam := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
    have e2 : Set.Ici lam ∩ Set.Ico 0 1 = Set.Ico lam 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [e1, e2, Real.volume_Ico, Real.volume_Ico, sub_zero]
  · rw [Set.disjoint_left]
    rintro ⟨u, sf, sg⟩ h1 h2
    have a1 : u < lam := h1.1
    have a2 : lam ≤ u := h2.1
    linarith
  · exact measurableSet_Ici.prod (MeasurableSet.univ.prod hBm)

theorem sim_mix {S : Set ℝ} {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hg0 : ∀ p ∈ S, 0 ≤ g p) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) : Sim S (fun p => lam * f p + (1 - lam) * g p) := by
  obtain ⟨F, CF, hF⟩ := hf
  obtain ⟨G, CG, hG⟩ := hg
  refine ⟨mixFactory lam F G, max CF CG, fun p hp => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hF p hp
  obtain ⟨g1, g2, g3⟩ := hG p hp
  unfold factoryTerminates factoryTrue factoryCost at *
  simp only [mix_stopMass lam hl0 hl1]
  have hsum : ENNReal.ofReal lam + ENNReal.ofReal (1 - lam) = 1 := by
    rw [← ENNReal.ofReal_add hl0 (by linarith)]; simp
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ n, ENNReal.ofReal lam * stopMass F p n false +
        ENNReal.ofReal (1 - lam) * stopMass G p n false +
        (ENNReal.ofReal lam * stopMass F p n true + ENNReal.ofReal (1 - lam) * stopMass G p n true)
        = ENNReal.ofReal lam * (stopMass F p n false + stopMass F p n true) +
          ENNReal.ofReal (1 - lam) * (stopMass G p n false + stopMass G p n true) := by
      intro n; ring
    simp_rw [this]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, f1, g1, mul_one, mul_one,
      hsum]
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, f2, g2,
      ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mul_nonneg hl0 (hf0 p hp)) (mul_nonneg (by linarith) (hg0 p hp))]
  · have : ∀ n : ℕ, (n : ℝ≥0∞) * (ENNReal.ofReal lam * stopMass F p n false +
        ENNReal.ofReal (1 - lam) * stopMass G p n false +
        (ENNReal.ofReal lam * stopMass F p n true + ENNReal.ofReal (1 - lam) * stopMass G p n true))
        = ENNReal.ofReal lam * ((n : ℝ≥0∞) * (stopMass F p n false + stopMass F p n true)) +
          ENNReal.ofReal (1 - lam) * ((n : ℝ≥0∞) * (stopMass G p n false + stopMass G p n true)) := by
      intro n; ring
    simp_rw [this]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    calc ENNReal.ofReal lam * (∑' n : ℕ, (n : ℝ≥0∞) * (stopMass F p n false + stopMass F p n true))
          + ENNReal.ofReal (1 - lam) *
            (∑' n : ℕ, (n : ℝ≥0∞) * (stopMass G p n false + stopMass G p n true))
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (max CF CG) +
          ENNReal.ofReal (1 - lam) * ENNReal.ofReal (max CF CG) := by
          gcongr
          · exact f3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          · exact g3.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      _ = ENNReal.ofReal (max CF CG) := by rw [← add_mul, hsum, one_mul]

/-! ## The Nacu–Peres child statements (bounded-expected-cost versions) -/

/-- NP Theorem 1 (p. 2 / p. 11): `2p` on `[0, 1/2 - 4ε]`. -/
def NP_Thm1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/8 → Sim (Set.Icc 0 (1/2 - 4*ε)) (fun p => 2 * p)

/-- NP Proposition 14(i) (p. 14): products. -/
def NP_Prop14_mul : Prop :=
  ∀ (S : Set ℝ) (f g : ℝ → ℝ), S ⊆ Set.Icc 0 1 → Sim S f → Sim S g →
    (∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p) → Sim S (fun p => f p * g p)

/-- NP Proposition 14(ii) (p. 14): composition. -/
def NP_Prop14_comp : Prop :=
  ∀ (S T : Set ℝ) (f g : ℝ → ℝ), S ⊆ Set.Icc 0 1 → T ⊆ Set.Icc 0 1 → Sim T f → Sim S g →
    (∀ p ∈ S, g p ∈ T) → Sim S (fun p => f (g p))

/-- NP Proposition 14(iii) (p. 14): sums bounded away from 1. -/
def NP_Prop14_add : Prop :=
  ∀ (S : Set ℝ) (f g : ℝ → ℝ) (ε : ℝ), S ⊆ Set.Icc 0 1 → 0 < ε → Sim S f → Sim S g →
    (∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p ∧ f p + g p < 1 - ε) → Sim S (fun p => f p + g p)

/-- NP Proposition 16 (p. 15): power series with nonnegative coefficients. -/
def NP_Prop16 : Prop :=
  ∀ (a : ℕ → ℝ) (t ε : ℝ), (∀ n, 0 ≤ a n) → 0 < t → t ≤ 1 → 0 < ε →
    Summable (fun n => a n * t ^ n) → ∑' n, a n * t ^ n < 1 →
    Sim (Set.Icc 0 (t - 2*ε)) (fun p => ∑' n, a n * p ^ n)

/-- NP Theorem 19 (p. 16-17), conformal step: after the Möbius-type change of variables
`φ = g₂ ∘ g₁ⁿ`, `f` becomes a power series converging on a neighbourhood of `φ([a,b])`. -/
def NP_Thm19_conformal : Prop :=
  ∀ (a b : ℝ) (f : ℝ → ℝ), 0 < a → a ≤ b → b < 1 → (∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x) →
    ∃ (t c : ℝ) (n : ℕ) (d : ℕ → ℝ) (r : ℝ), 0 < t ∧ 0 < c ∧
      (∀ x ∈ Set.Icc a b, (x - a + t) * (b - a + 2*t) / (c * (b + t - x)) < 1) ∧
      (∀ x ∈ Set.Icc a b,
        (1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) /
          (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) < r) ∧
      0 < n ∧ Summable (fun k => |d k| * r ^ k) ∧
      ∀ x ∈ Set.Icc a b, HasSum (fun k => d k * ((1 - ((x - a + t) * (b - a + 2*t) /
          (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) /
          (c * (b + t - x))) ^ n)) ^ k) (f x)

/-! ## Derived results -/

/-- **NP Proposition 14(iii)** (p. 14–15), proved from Theorem 1 and Proposition 14(ii) exactly
as in NP: `f + g = h ∘ ψ` with `h(p) = 2p` and `ψ = (f+g)/2` a fair mixture. -/
theorem np_prop14_add_proved (hT1 : NP_Thm1) (hComp : NP_Prop14_comp) : NP_Prop14_add := by
  intro S f g ε hS hε hf hg hfg
  have hψ := sim_mix hf hg (fun p hp => (hfg p hp).1) (fun p hp => (hfg p hp).2.1)
    (lam := 1/2) (by norm_num) (by norm_num)
  set ε0 := min ε (1/2) with hε0
  have hε00 : 0 < ε0 := lt_min hε (by norm_num)
  have hε0e : ε0 ≤ ε := min_le_left _ _
  have hε01 : ε0 ≤ 1/2 := min_le_right _ _
  have hT := hT1 (ε0/8) (by positivity) (by linarith)
  have := hComp S (Set.Icc 0 (1/2 - 4*(ε0/8))) (fun p => 2 * p) _ hS
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hT hψ (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hfg p hp
      exact ⟨by positivity, by linarith⟩)
  exact this.congr fun p _ => by ring

section Derived

variable (hT1 : NP_Thm1) (hMul : NP_Prop14_mul) (hComp : NP_Prop14_comp)
  (hAdd : NP_Prop14_add) (h16 : NP_Prop16)

include hMul in
lemma sim_const_mul {S : Set ℝ} {f : ℝ → ℝ} (hS : S ⊆ Set.Icc 0 1) (hf : Sim S f)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Sim S (fun p => c * f p) :=
  hMul S (fun _ => c) f hS (sim_const S c hc0 hc1) hf fun p hp => ⟨hc0, hf0 p hp⟩

include hT1 hComp in
lemma sim_pow2 {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ (n : ℕ) (q : ℝ → ℝ), Sim S q → (∀ p ∈ S, 0 ≤ q p ∧ 2 ^ n * q p ≤ 1 - ε) →
      Sim S (fun p => 2 ^ n * q p) := by
  intro n
  induction n with
  | zero => intro q hq _; exact hq.congr fun p _ => by ring
  | succ n ih =>
    intro q hq hb
    have h1 : Sim S (fun p => 2 ^ n * q p) := ih q hq fun p hp => by
      obtain ⟨h0, h2⟩ := hb p hp
      refine ⟨h0, ?_⟩
      have : (0:ℝ) ≤ 2 ^ n * q p := by positivity
      rw [pow_succ] at h2; nlinarith
    have hT : Sim (Set.Icc 0 (1/2 - 4*(ε/8))) (fun p => 2 * p) :=
      hT1 (ε/8) (by positivity) (by linarith)
    have := hComp S _ (fun p => 2 * p) (fun p => 2 ^ n * q p) hS
      (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hT h1 (fun p hp => by
        obtain ⟨h0, h2⟩ := hb p hp
        refine ⟨by positivity, ?_⟩
        rw [pow_succ] at h2; linarith)
    exact this.congr fun p _ => by ring

include hT1 hMul hComp in
/-- **NP Proposition 15** (p. 15): scaling by `a > 0` when `a f < 1 - ε`. -/
theorem sim_scale {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f : ℝ → ℝ} (hf : Sim S f)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hb : ∀ p ∈ S, a * f p < 1 - ε) : Sim S (fun p => a * f p) := by
  set ε' := min ε (1/2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have hq := sim_const_mul hMul hS hf hf0 (c := a / 2 ^ n) (by positivity)
    (by rw [div_le_one h2n]; exact hn.le)
  have := sim_pow2 hT1 hComp hS hε'0 hε'1 n _ hq (fun p hp => by
    refine ⟨mul_nonneg (by positivity) (hf0 p hp), ?_⟩
    have := hb p hp
    rw [← mul_assoc, mul_div_cancel₀ _ h2n.ne']
    linarith [min_le_left ε (1/2)])
  exact this.congr fun p _ => by field_simp

include hAdd in
/-- **NP Proposition 14(iv)** (p. 14): differences bounded away from 0. -/
theorem sim_sub {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) (hg0 : ∀ p ∈ S, 0 ≤ g p) {ε : ℝ}
    (hε : 0 < ε) (hfg : ∀ p ∈ S, ε < f p - g p) : Sim S (fun p => f p - g p) := by
  have h1 := sim_compl hf hf0
  have h2 := hAdd S (fun p => 1 - f p) g ε hS hε h1 hg (fun p hp => by
    refine ⟨by linarith [hf1 p hp], hg0 p hp, by linarith [hfg p hp]⟩)
  have h3 := sim_compl h2 (fun p hp => by
    have := hf1 p hp; have := hg0 p hp; linarith)
  exact h3.congr fun p _ => by ring

lemma sim_empty (f : ℝ → ℝ) : Sim ∅ f := ⟨constFactory 0, 0, fun _ hp => absurd hp (by simp)⟩

include hT1 hMul hComp hAdd h16 in
/-- **NP Proposition 17** (p. 16): power series with arbitrary real coefficients, on a set
whose supremum is below the radius of convergence, with values in `(ε, 1-ε)`. -/
theorem sim_series {S : Set ℝ} (a : ℕ → ℝ) {s r ε : ℝ} (hS : S ⊆ Set.Icc 0 s) (hs1 : s < 1)
    (hsr : s < r) (hsum : Summable (fun n => |a n| * r ^ n)) (hε : 0 < ε)
    (hb : ∀ p ∈ S, ε < ∑' n, a n * p ^ n ∧ ∑' n, a n * p ^ n < 1 - ε) :
    Sim S (fun p => ∑' n, a n * p ^ n) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact sim_empty _
  have hs0 : 0 ≤ s := (hS hp0).1.trans (hS hp0).2
  set t := min r 1 with ht
  have hst : s < t := lt_min hsr hs1
  have ht0 : 0 < t := hs0.trans_lt hst
  have htr : t ≤ r := min_le_left _ _
  have ht1 : t ≤ 1 := min_le_right _ _
  have hS1 : S ⊆ Set.Icc 0 1 := fun p hp => ⟨(hS hp).1, (hS hp).2.trans (by linarith)⟩
  -- domination
  have hdom : ∀ p, 0 ≤ p → p ≤ r → ∀ n, |a n| * p ^ n ≤ |a n| * r ^ n := fun p hp hpr n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpr n) (abs_nonneg _)
  have hsumt : Summable (fun n => |a n| * t ^ n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (hdom t ht0.le htr) hsum
  set M := ∑' n, |a n| * t ^ n with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun n => by positivity
  set K := 2 * M + 1 with hK
  have hK0 : 0 < K := by positivity
  set ap : ℕ → ℝ := fun n => max (a n) 0 / K
  set am : ℕ → ℝ := fun n => max (-a n) 0 / K
  have hap0 : ∀ n, 0 ≤ ap n := fun n => div_nonneg (le_max_right _ _) hK0.le
  have ham0 : ∀ n, 0 ≤ am n := fun n => div_nonneg (le_max_right _ _) hK0.le
  have hapl : ∀ n, ap n ≤ |a n| / K := fun n =>
    div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hK0.le
  have haml : ∀ n, am n ≤ |a n| / K := fun n =>
    div_le_div_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) hK0.le
  have hsumK : ∀ p, 0 ≤ p → p ≤ r → Summable (fun n => |a n| / K * p ^ n) := fun p hp hpr =>
    (Summable.of_nonneg_of_le (fun n => by positivity) (hdom p hp hpr) hsum).div_const K
      |>.congr fun n => by ring
  have hsP : ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → (∀ n, c n ≤ |a n| / K) → ∀ p, 0 ≤ p → p ≤ r →
      Summable (fun n => c n * p ^ n) := fun c hc0 hcl p hp hpr =>
    Summable.of_nonneg_of_le (fun n => by have := hc0 n; positivity)
      (fun n => mul_le_mul_of_nonneg_right (hcl n) (by positivity)) (hsumK p hp hpr)
  have hlt : ∀ (c : ℕ → ℝ), (∀ n, 0 ≤ c n) → (∀ n, c n ≤ |a n| / K) → ∀ p, 0 ≤ p → p ≤ t →
      ∑' n, c n * p ^ n < 1 := fun c hc0 hcl p hp hpt => by
    calc ∑' n, c n * p ^ n ≤ ∑' n, |a n| / K * t ^ n := by
          refine Summable.tsum_le_tsum (fun n => ?_) (hsP c hc0 hcl p hp (hpt.trans htr))
            (hsumK t ht0.le htr)
          exact mul_le_mul (hcl n) (pow_le_pow_left₀ hp hpt n) (by positivity)
            (div_nonneg (abs_nonneg _) hK0.le)
      _ = M / K := by rw [hM, ← tsum_div_const]; congr 1; funext n; ring
      _ < 1 := by rw [div_lt_one hK0]; linarith
  have hG := h16 ap t ((t - s)/2) hap0 ht0 ht1 (by linarith)
    (hsP ap hap0 hapl t ht0.le htr) (hlt ap hap0 hapl t ht0.le le_rfl)
  have hH := h16 am t ((t - s)/2) ham0 ht0 ht1 (by linarith)
    (hsP am ham0 haml t ht0.le htr) (hlt am ham0 haml t ht0.le le_rfl)
  rw [show t - 2 * ((t - s) / 2) = s by ring] at hG hH
  have hdiff : ∀ p ∈ S, (∑' n, ap n * p ^ n) - (∑' n, am n * p ^ n) =
      (∑' n, a n * p ^ n) / K := by
    intro p hp
    have hp0 := (hS hp).1
    have hpr : p ≤ r := (hS hp).2.trans hsr.le
    rw [← (hsP ap hap0 hapl p hp0 hpr).tsum_sub (hsP am ham0 haml p hp0 hpr), ← tsum_div_const]
    congr 1; funext n
    simp only [ap, am]
    rcases le_total 0 (a n) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsub := sim_sub hAdd hS1 (hG.mono hS) (hH.mono hS)
    (fun p hp => tsum_nonneg fun n => mul_nonneg (hap0 n) (pow_nonneg (hS hp).1 n))
    (fun p hp => (hlt ap hap0 hapl p (hS hp).1 ((hS hp).2.trans hst.le)).le)
    (fun p hp => tsum_nonneg fun n => mul_nonneg (ham0 n) (pow_nonneg (hS hp).1 n))
    (ε := ε / K) (by positivity) (fun p hp => by
      rw [hdiff p hp]; exact div_lt_div_of_pos_right (hb p hp).1 hK0)
  have hsub' : Sim S (fun p => (∑' n, a n * p ^ n) / K) := hsub.congr hdiff
  have := sim_scale hT1 hMul hComp hS1 hsub'
    (fun p hp => div_nonneg (hε.le.trans (hb p hp).1.le) hK0.le) hK0 hε
    (fun p hp => by rw [mul_div_cancel₀ _ hK0.ne']; exact (hb p hp).2)
  exact this.congr fun p _ => by field_simp

include hT1 hMul hComp hAdd h16 in
/-- Linear functions with values in `(ε, 1-ε)` (special case of Proposition 17). -/
theorem sim_linear {S : Set ℝ} {s : ℝ} (hS : S ⊆ Set.Icc 0 s) (hs1 : s < 1) (α β : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hb : ∀ p ∈ S, ε < α * p + β ∧ α * p + β < 1 - ε) :
    Sim S (fun p => α * p + β) := by
  set a : ℕ → ℝ := fun n => if n = 0 then β else if n = 1 then α else 0
  have hfin : ∀ p : ℝ, ∀ n ∉ Finset.range 2, a n * p ^ n = 0 := by
    intro p n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hval : ∀ p : ℝ, ∑' n, a n * p ^ n = α * p + β := by
    intro p
    rw [tsum_eq_sum (hfin p)]
    simp [a, Finset.sum_range_succ]; ring
  have hsum : Summable (fun n => |a n| * 1 ^ n) := by
    refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    simp [a, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have := sim_series hT1 hMul hComp hAdd h16 a hS hs1 hs1 hsum hε
    (fun p hp => by rw [hval]; exact hb p hp)
  exact this.congr fun p _ => hval p

include hT1 hMul hComp h16 in
/-- **NP Proposition 18** (p. 16): quotients. -/
theorem sim_div {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : Sim S f) (hg : Sim S g)
    (hf0 : ∀ p ∈ S, 0 ≤ f p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hg1 : ∀ p ∈ S, ε < g p ∧ g p ≤ 1) (hfg : ∀ p ∈ S, f p / g p < 1 - ε) :
    Sim S (fun p => f p / g p) := by
  set C := ε / 2 with hC
  set t := 1 - 5 * ε / 8 with ht
  have hgeo : ∀ q : ℝ, 0 ≤ q → q < 1 → HasSum (fun n => C * q ^ n) (C / (1 - q)) := by
    intro q hq0 hq1
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
    simpa [div_eq_mul_inv] using this
  have h16' := h16 (fun _ => C) t (3 * ε / 16) (fun _ => by positivity) (by linarith)
    (by linarith) (by positivity) (hgeo t (by linarith) (by linarith)).summable
    (by rw [(hgeo t (by linarith) (by linarith)).tsum_eq, ht, div_lt_one (by linarith)]; linarith)
  rw [show t - 2 * (3 * ε / 16) = 1 - ε by rw [ht]; ring] at h16'
  have hR := sim_refl h16' (S := Set.Icc ε 1) (fun p hp => ⟨by linarith [hp.2], by linarith [hp.1]⟩)
  have hψ := hComp S (Set.Icc ε 1) _ g hS (fun x hx => ⟨by linarith [hx.1], hx.2⟩) hR hg
    (fun p hp => ⟨(hg1 p hp).1.le, (hg1 p hp).2⟩)
  have hψv : ∀ p ∈ S, (∑' n, C * (1 - g p) ^ n) = C / g p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hg1 p hp
    rw [(hgeo (1 - g p) (by linarith) (by linarith)).tsum_eq]; congr 1; ring
  have hψ' : Sim S (fun p => C / g p) := hψ.congr hψv
  have hprod := hMul S f (fun p => C / g p) hS hf hψ' (fun p hp =>
    ⟨hf0 p hp, div_nonneg (by positivity) (hε.trans (hg1 p hp).1).le⟩)
  have := sim_scale hT1 hMul hComp hS hprod (fun p hp =>
      mul_nonneg (hf0 p hp) (div_nonneg (by positivity) (hε.trans (hg1 p hp).1).le))
    (a := 2 / ε) (by positivity) hε (fun p hp => by
      have := hfg p hp
      have hg0 : 0 < g p := hε.trans (hg1 p hp).1
      calc 2 / ε * (f p * (C / g p)) = f p / g p := by rw [hC]; field_simp
        _ < 1 - ε := this)
  exact this.congr fun p hp => by
    have hg0 : 0 < g p := hε.trans (hg1 p hp).1
    rw [hC]; field_simp

include hMul in
lemma sim_pow {S : Set ℝ} (hS : S ⊆ Set.Icc 0 1) {u : ℝ → ℝ} (hu : Sim S u)
    (hu0 : ∀ p ∈ S, 0 ≤ u p) : ∀ n : ℕ, Sim S (fun p => u p ^ n) := by
  intro n
  induction n with
  | zero => exact (sim_const S 1 zero_le_one le_rfl).congr fun p _ => by simp
  | succ n ih =>
    exact (hMul S _ u hS ih hu fun p hp => ⟨pow_nonneg (hu0 p hp) n, hu0 p hp⟩).congr
      fun p _ => by ring

/-- the Möbius-type map `g₃(z) = (1-z)/(1+z)` on `[m, M] ⊂ (0,1)` -/
lemma sim_g3 (hT1 : NP_Thm1) (hMul : NP_Prop14_mul) (hComp : NP_Prop14_comp)
    (hAdd : NP_Prop14_add) (h16 : NP_Prop16) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hM : M < 1) : Sim (Set.Icc m M) (fun z => (1 - z) / (1 + z)) := by
  have hT : Set.Icc m M ⊆ Set.Icc 0 M := fun z hz => ⟨hm.le.trans hz.1, hz.2⟩
  have hnum := sim_linear hT1 hMul hComp hAdd h16 hT hM (-1/2) (1/2) (ε := (1 - M)/4)
    (by linarith) (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  have hden := sim_linear hT1 hMul hComp hAdd h16 hT hM (1/2) (1/2) (ε := (1 - M)/4)
    (by linarith) (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have hS : Set.Icc m M ⊆ Set.Icc 0 1 := fun z hz => ⟨hm.le.trans hz.1, hz.2.trans hM.le⟩
  have := sim_div hT1 hMul hComp h16 hS hnum hden (fun z hz => by linarith [hz.2])
    (ε := min (m/2) (1/4)) (lt_min (by linarith) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
    (fun z hz => ⟨(min_le_right _ _).trans_lt (by linarith [hz.1]), by linarith [hz.2]⟩)
    (fun z hz => by
      have h1 := hz.1
      have hz0 : 0 < 1/2 * z + 1/2 := by linarith
      rw [div_lt_iff₀ hz0]
      have := min_le_left (m/2) (1/4)
      nlinarith)
  exact this.congr fun z hz => by
    rw [div_eq_div_iff (by linarith [hz.1]) (by linarith [hz.1])]; ring

include hT1 hMul hComp hAdd h16 in
/-- **NP Theorem 19** (p. 16): real-analytic `f : [a,b] → (0,1)` has a simulation on `[a,b]`
(here: with uniformly bounded expected cost), assuming the conformal step. -/
theorem sim_analytic (hConf : NP_Thm19_conformal) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ Set.Icc a b, 0 < f x ∧ f x < 1) : Sim (Set.Icc a b) f := by
  obtain ⟨t, c, n, d, r, ht, hc, hu1, hφr, hn, hsum, hser⟩ := hConf a b f ha hab hb hf
  set I := Set.Icc a b with hI
  have hI01 : I ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
  have hI0b : I ⊆ Set.Icc 0 b := fun x hx => ⟨ha.le.trans hx.1, hx.2⟩
  have haI : a ∈ I := ⟨le_rfl, hab⟩
  have hbI : b ∈ I := ⟨hab, le_rfl⟩
  set K := b - a + 2*t with hK
  have hK0 : 0 < K := by linarith
  set u : ℝ → ℝ := fun x => (x - a + t) * K / (c * (b + t - x)) with hu
  have hu1' : ∀ x ∈ I, u x < 1 := hu1
  have hpos1 : ∀ x ∈ I, 0 < x - a + t := fun x hx => by linarith [hx.1]
  have hpos2 : ∀ x ∈ I, 0 < b + t - x := fun x hx => by linarith [hx.2]
  have hu0 : ∀ x ∈ I, 0 < u x := fun x hx => by
    exact div_pos (mul_pos (hpos1 x hx) hK0) (mul_pos hc (hpos2 x hx))
  have humono : ∀ x ∈ I, u a ≤ u x ∧ u x ≤ u b := by
    intro x hx
    have h1 := hpos1 x hx; have h2 := hpos2 x hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [hu]
    constructor
    · exact div_le_div₀ (mul_pos h1 hK0).le (by nlinarith) (mul_pos hc h2) (by nlinarith)
    · exact div_le_div₀ (by nlinarith) (by nlinarith) (mul_pos hc (by linarith)) (by nlinarith)
  -- Step 1: `u` is a ratio of two simulable linear functions
  set μ := 1 / (2 * (b - a + t)) with hμ
  have hbat : 0 < b - a + t := by linarith
  have hμ0 : 0 < μ := div_pos one_pos (by linarith)
  have hμ' : μ * (b - a + t) = 1/2 := by
    rw [hμ, div_mul_eq_mul_div, one_mul, div_eq_iff (by linarith)]; ring
  set D : ℝ → ℝ := fun x => -μ * x + μ * (b + t) with hD
  set N : ℝ → ℝ := fun x => K * μ / c * x + K * μ / c * (t - a) with hN
  have hNDu : ∀ x ∈ I, N x / D x = u x := by
    intro x hx
    have := hpos2 x hx
    simp only [hN, hD, hu]
    rw [div_eq_div_iff (by nlinarith) (by positivity)]
    field_simp; ring
  have hDb : ∀ x ∈ I, μ * t ≤ D x ∧ D x ≤ 1/2 := by
    intro x hx; simp only [hD]
    constructor <;> nlinarith [hx.1, hx.2]
  have hNlow : ∀ x ∈ I, K * μ / c * t ≤ N x := by
    intro x hx; simp only [hN]
    have : 0 ≤ K * μ / c := by positivity
    nlinarith [hx.1]
  have hNup : ∀ x ∈ I, N x < 1/2 := by
    intro x hx
    have hD0 : 0 < D x := lt_of_lt_of_le (by positivity) (hDb x hx).1
    have := hNDu x hx
    have h1 := hu1' x hx
    rw [← this, div_lt_one hD0] at h1
    linarith [(hDb x hx).2]
  have hNs : Sim I N := sim_linear hT1 hMul hComp hAdd h16 hI0b hb _ _
    (ε := min (K * μ / c * t / 2) (1/4)) (lt_min (by positivity) (by norm_num))
    (fun x hx => ⟨lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by
        have : 0 < K * μ / c * t := by positivity
        linarith)) (hNlow x hx),
      by linarith [hNup x hx, min_le_right (K * μ / c * t / 2) (1/4)]⟩)
  have hDs : Sim I D := sim_linear hT1 hMul hComp hAdd h16 hI0b hb _ _
    (ε := min (μ * t / 2) (1/4)) (lt_min (by positivity) (by norm_num))
    (fun x hx => ⟨lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by
        have : 0 < μ * t := by positivity
        linarith)) (hDb x hx).1,
      by linarith [(hDb x hx).2, min_le_right (μ * t / 2) (1/4)]⟩)
  set ε1 := min (min (μ * t / 2) ((1 - u b) / 2)) (1/2) with hε1
  have hub := hu1' b hbI
  have hε10 : 0 < ε1 := lt_min (lt_min (by positivity) (by linarith)) (by norm_num)
  have hε1a : ε1 ≤ μ * t / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1b : ε1 ≤ (1 - u b) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1c : ε1 ≤ 1/2 := min_le_right _ _
  have hus : Sim I u := by
    have := sim_div hT1 hMul hComp h16 hI01 hNs hDs
      (fun x hx => le_trans (by positivity) (hNlow x hx)) hε10 (by linarith)
      (fun x hx => ⟨by
          have := (hDb x hx).1
          have : 0 < μ * t := by positivity
          linarith,
        by linarith [(hDb x hx).2]⟩)
      (fun x hx => by rw [hNDu x hx]; linarith [(humono x hx).2])
    exact this.congr hNDu
  -- Step 2: `v = uⁿ`
  have hv : Sim I (fun x => u x ^ n) := sim_pow hMul hI01 hus (fun x hx => (hu0 x hx).le) n
  set m := u a ^ n with hm
  set M := u b ^ n with hM
  have hm0 : 0 < m := pow_pos (hu0 a haI) n
  have hvI : ∀ x ∈ I, m ≤ u x ^ n ∧ u x ^ n ≤ M := fun x hx =>
    ⟨pow_le_pow_left₀ (hu0 a haI).le (humono x hx).1 n,
      pow_le_pow_left₀ (hu0 x hx).le (humono x hx).2 n⟩
  have hmM : m ≤ M := (hvI a haI).2
  have hM1 : M < 1 := pow_lt_one₀ (hu0 b hbI).le hub hn.ne'
  -- Step 3: `φ = g₃ ∘ v`
  have hg3 := sim_g3 hT1 hMul hComp hAdd h16 hm0 hmM hM1
  have hTI : Set.Icc m M ⊆ Set.Icc 0 1 := fun z hz => ⟨hm0.le.trans hz.1, hz.2.trans hM1.le⟩
  have hφ : Sim I (fun x => (1 - u x ^ n) / (1 + u x ^ n)) :=
    hComp I (Set.Icc m M) _ (fun x => u x ^ n) hI01 hTI hg3 hv hvI
  set φ : ℝ → ℝ := fun x => (1 - u x ^ n) / (1 + u x ^ n) with hφdef
  have hφb : ∀ x ∈ I, 0 ≤ φ x ∧ φ x ≤ φ a := by
    intro x hx
    obtain ⟨h1, h2⟩ := hvI x hx
    simp only [hφdef]
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hφa1 : φ a < 1 := by
    simp only [hφdef]; rw [div_lt_one (by linarith)]; linarith
  have hφar : φ a < r := hφr a haI
  -- Step 4: the power series `F` on `φ([a,b])`
  have hcont : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, haI⟩ hcont
  obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, haI⟩ hcont
  set εf := min (f x0) (1 - f x1) / 2 with hεf
  have hεf0 : 0 < εf := by
    have := (hr x0 hx0).1; have := (hr x1 hx1).2
    exact half_pos (lt_min (by linarith) (by linarith))
  have hfb : ∀ x ∈ I, εf < f x ∧ f x < 1 - εf := by
    intro x hx
    have h0 : f x0 ≤ f x := hmin hx
    have h1 : f x ≤ f x1 := hmax hx
    have := (hr x0 hx0).1; have := (hr x1 hx1).2
    have := min_le_left (f x0) (1 - f x1); have := min_le_right (f x0) (1 - f x1)
    constructor <;> linarith
  have hFval : ∀ x ∈ I, (∑' k, d k * φ x ^ k) = f x := fun x hx => (hser x hx).tsum_eq
  have hFs : Sim (φ '' I) (fun y => ∑' k, d k * y ^ k) := by
    refine sim_series hT1 hMul hComp hAdd h16 d (s := φ a) (r := r) ?_ hφa1 hφar hsum hεf0 ?_
    · rintro y ⟨x, hx, rfl⟩; exact hφb x hx
    · rintro y ⟨x, hx, rfl⟩; rw [hFval x hx]; exact hfb x hx
  -- Step 5: compose
  have := hComp I (φ '' I) _ φ hI01
    (by rintro y ⟨x, hx, rfl⟩; exact ⟨(hφb x hx).1, (hφb x hx).2.trans hφa1.le⟩)
    hFs hφ (fun x hx => Set.mem_image_of_mem φ hx)
  exact this.congr hFval

end Derived

/-- **NP Theorem 2 / Theorem 19, assembled** from the Nacu–Peres child results. -/
theorem analytic_factory_of_children (hT1 : NP_Thm1) (hMul : NP_Prop14_mul)
    (hComp : NP_Prop14_comp) (h16 : NP_Prop16) (hConf : NP_Thm19_conformal)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x)
    (hr : ∀ x ∈ Set.Icc a b, 0 < f x ∧ f x < 1) :
    ∃ (F : CoinFactory) (Cf : ℝ), 0 < Cf ∧ ∀ p ∈ Set.Icc a b,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
      factoryCost F p ≤ ENNReal.ofReal Cf := by
  obtain ⟨F, C, hF⟩ := sim_analytic hT1 hMul hComp (np_prop14_add_proved hT1 hComp) h16 hConf
    ha hab hb hf hr
  refine ⟨F, max C 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF p hp
  exact ⟨h1, h2, h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end AuxNP

/-! ### Probability-generating-function factories via the pathwise sandwich (Prop. 3 ⇐) -/

namespace AuxAF

open Classical in
/-- indicator that the first `N` flips (among `n`) are all heads -/
noncomputable def ind (N n : ℕ) (x : Fin n → Bool) : ℝ :=
  if ∀ i : Fin n, (i : ℕ) < N → x i = true then 1 else 0

lemma ind_nonneg (N n : ℕ) (x : Fin n → Bool) : 0 ≤ ind N n x := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (N n : ℕ) (x : Fin n → Bool) : ind N n x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_init {N n : ℕ} (hN : N ≤ n) (x : Fin (n+1) → Bool) :
    ind N (n+1) x = ind N n (Fin.init x) := by
  unfold ind
  congr 1
  apply propext
  constructor
  · intro h i hi; exact h i.castSucc hi
  · intro h i hi
    have : (i : ℕ) < n := by omega
    have := h ⟨i, this⟩ hi
    simpa [Fin.init] using this

lemma ind_succ_le {n : ℕ} (x : Fin (n+1) → Bool) :
    ind (n+1) (n+1) x ≤ ind n n (Fin.init x) := by
  unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (fun (i : Fin n) hi => h1 i.castSucc (by rw [Fin.coe_castSucc]; omega)) h2
  · norm_num
  · norm_num

lemma E_ind (q : ℝ) (N : ℕ) : ∀ n, N ≤ n → E q n (ind N n) = q ^ N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    unfold E
    rw [Finset.sum_eq_single (fun _ : Fin N => true)]
    · have : ind N N (fun _ => true) = 1 := by unfold ind; simp
      rw [this, mul_one, wt]; simp
    · intro x _ hx
      have : ind N N x = 0 := by
        unfold ind
        rw [if_neg]
        intro h; apply hx; funext i; exact h i i.isLt
      rw [this, mul_zero]
    · simp
  | succ n hn ih =>
    rw [← ih, ← marginal q n (ind N n)]
    unfold E
    exact Finset.sum_congr rfl fun x _ => by rw [ind_init hn]

end AuxAF

namespace AuxAF

section pgf
variable (b : ℕ → ℝ)

/-- tail mass `∑_{N > n} b N` -/
noncomputable def pgfT (n : ℕ) : ℝ := ∑' N, b (N + (n+1))
noncomputable def pgfL (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ N ∈ Finset.range (n+1), b N * ind N n x
noncomputable def pgfM (n : ℕ) (x : Fin n → Bool) : ℝ := pgfL b n x + pgfT b n * ind n n x

variable {b} (hb0 : ∀ n, 0 ≤ b n) (hbs : Summable b) (hb1 : ∑' n, b n ≤ 1)
include hb0

lemma pgfT_nonneg (n : ℕ) : 0 ≤ pgfT b n := tsum_nonneg fun N => hb0 _

lemma pgfL_nonneg (n : ℕ) (x : Fin n → Bool) : 0 ≤ pgfL b n x :=
  Finset.sum_nonneg fun N _ => mul_nonneg (hb0 N) (ind_nonneg _ _ _)

lemma pgfL_le_M (n : ℕ) (x : Fin n → Bool) : pgfL b n x ≤ pgfM b n x :=
  le_add_of_nonneg_right (mul_nonneg (pgfT_nonneg hb0 n) (ind_nonneg _ _ _))

include hbs in
lemma pgf_split (n : ℕ) : ∑ N ∈ Finset.range (n+1), b N + pgfT b n = ∑' N, b N :=
  hbs.sum_add_tsum_nat_add (n+1)

include hbs in
lemma pgfT_succ (n : ℕ) : pgfT b n = b (n+1) + pgfT b (n+1) := by
  have h1 := pgf_split hb0 hbs n; have h2 := pgf_split hb0 hbs (n+1)
  rw [Finset.sum_range_succ] at h2
  linarith

include hbs hb1 in
lemma pgfM_le_one (n : ℕ) (x : Fin n → Bool) : pgfM b n x ≤ 1 := by
  unfold pgfM pgfL
  calc ∑ N ∈ Finset.range (n+1), b N * ind N n x + pgfT b n * ind n n x
      ≤ ∑ N ∈ Finset.range (n+1), b N + pgfT b n := by
        gcongr with N hN
        · exact mul_le_of_le_one_right (hb0 N) (ind_le_one _ _ _)
        · exact mul_le_of_le_one_right (pgfT_nonneg hb0 n) (ind_le_one _ _ _)
    _ ≤ 1 := by rw [pgf_split hb0 hbs]; exact hb1

omit hb0 in
lemma pgfL_succ (n : ℕ) (x : Fin (n+1) → Bool) :
    pgfL b (n+1) x = pgfL b n (Fin.init x) + b (n+1) * ind (n+1) (n+1) x := by
  unfold pgfL
  rw [Finset.sum_range_succ (fun N => b N * ind N (n+1) x)]
  congr 1
  exact Finset.sum_congr rfl fun N hN => by
    rw [ind_init (Nat.lt_succ_iff.1 (Finset.mem_range.1 hN))]

lemma pgfL_mono (n : ℕ) (x : Fin (n+1) → Bool) : pgfL b n (Fin.init x) ≤ pgfL b (n+1) x := by
  rw [pgfL_succ]
  exact le_add_of_nonneg_right (mul_nonneg (hb0 _) (ind_nonneg _ _ _))

include hbs in
lemma pgfM_anti (n : ℕ) (x : Fin (n+1) → Bool) : pgfM b (n+1) x ≤ pgfM b n (Fin.init x) := by
  unfold pgfM
  rw [pgfL_succ, pgfT_succ hb0 hbs n]
  have h1 := ind_succ_le x
  have h2 := pgfT_nonneg hb0 (n+1)
  have h3 := hb0 (n+1)
  have h4 := ind_nonneg (n+1) (n+1) x
  nlinarith

omit hb0 in
lemma E_pgfL (q : ℝ) (n : ℕ) : E q n (pgfL b n) = ∑ N ∈ Finset.range (n+1), b N * q ^ N := by
  unfold E pgfL
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [← E_ind q N n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hN)), E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit hb0 in
lemma E_pgfgap (q : ℝ) (n : ℕ) :
    E q n (fun x => pgfM b n x - pgfL b n x) = pgfT b n * q ^ n := by
  rw [← E_ind q n n le_rfl, E, E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by unfold pgfM; ring

include hbs in
lemma pgf_upp {q0 : ℝ} (hq1 : q0 < 1) (q : ℝ) (hq : q ∈ Set.Icc 0 q0) (n : ℕ) :
    (∑' n, b n * q ^ n) ≤ E q n (pgfM b n) := by
    have hq11 : q ≤ 1 := hq.2.trans hq1.le
    have hsq : Summable (fun n => b n * q ^ n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hb0 n) (pow_nonneg hq.1 n))
        (fun n => mul_le_of_le_one_right (hb0 n) (pow_le_one₀ hq.1 hq11)) hbs
    have hE : E q n (pgfM b n) = E q n (pgfL b n) + pgfT b n * q ^ n := by
      have h := E_pgfgap (b := b) q n
      rw [E_sub] at h
      linarith
    rw [hE, E_pgfL, ← hsq.sum_add_tsum_nat_add (n+1)]
    gcongr
    have hs1 : Summable (fun N => b (N + (n+1)) * q ^ (N + (n+1))) :=
      (summable_nat_add_iff (f := fun N => b N * q ^ N) (n+1)).2 hsq
    have hs2 : Summable (fun N => b (N + (n+1)) * q ^ n) :=
      ((summable_nat_add_iff (f := b) (n+1)).2 hbs).mul_right _
    have hle : ∀ N, b (N + (n+1)) * q ^ (N + (n+1)) ≤ b (N + (n+1)) * q ^ n := fun N =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.1 hq11 (by omega)) (hb0 _)
    calc ∑' N, b (N + (n+1)) * q ^ (N + (n+1)) ≤ ∑' N, b (N + (n+1)) * q ^ n :=
          Summable.tsum_le_tsum hle hs1 hs2
      _ = pgfT b n * q ^ n := by rw [pgfT, tsum_mul_right]

include hbs hb1 in
/-- the pathwise sandwich of the pgf factory -/
noncomputable def pgfSandwich {q0 : ℝ}
    (hq0 : 0 ≤ q0) (hq1 : q0 < 1) :
    PathSandwich 0 q0 (fun q => ∑' n, b n * q ^ n) where
  L := pgfL b
  M := pgfM b
  C := 1 / (1 - q0)
  L_nonneg := pgfL_nonneg hb0
  L_le_M := pgfL_le_M hb0
  M_le_one := pgfM_le_one hb0 hbs hb1
  L_mono := pgfL_mono hb0
  M_anti := pgfM_anti hb0 hbs
  low := fun q hq n => by
    have hsq : Summable (fun n => b n * q ^ n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hb0 n) (pow_nonneg hq.1 n))
        (fun n => mul_le_of_le_one_right (hb0 n) (pow_le_one₀ hq.1 (hq.2.trans hq1.le))) hbs
    rw [E_pgfL]
    exact hsq.sum_le_tsum _ fun N _ => mul_nonneg (hb0 N) (pow_nonneg hq.1 N)
  upp := fun q hq n => pgf_upp hb0 hbs hq1 q hq n
  summ := fun q hq K => by
    simp only [E_pgfgap]
    calc ∑ n ∈ Finset.range K, pgfT b n * q ^ n ≤ ∑ n ∈ Finset.range K, q0 ^ n := by
          gcongr with n hn
          have hS0 : 0 ≤ ∑ N ∈ Finset.range (n+1), b N := Finset.sum_nonneg fun N _ => hb0 N
          have hT1' : pgfT b n ≤ 1 := by linarith [pgf_split hb0 hbs n]
          calc pgfT b n * q ^ n ≤ 1 * q ^ n :=
                mul_le_mul_of_nonneg_right hT1' (pow_nonneg hq.1 n)
            _ ≤ q0 ^ n := by rw [one_mul]; exact pow_le_pow_left₀ hq.1 hq.2 n
      _ ≤ ∑' n, q0 ^ n := (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _
          fun n _ => pow_nonneg hq0 n
      _ = 1 / (1 - q0) := by rw [tsum_geometric_of_lt_one hq0 hq1, one_div]

end pgf
end AuxAF

namespace AuxNP
open AuxAF

/-- **pgf factory**: `H(q) = ∑ b_N q^N` with `b ≥ 0`, `∑ b ≤ 1` is simulable on `[0, q₀]`,
`q₀ < 1` (output heads iff the first `N` flips are heads, `N ∼ b`; realised through the pathwise
sandwich of Proposition 3). -/
theorem sim_pgf (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hbs : Summable b) (hb1 : ∑' n, b n ≤ 1)
    {q0 : ℝ} (hq0 : 0 ≤ q0) (hq1 : q0 < 1) :
    Sim (Set.Icc 0 q0) (fun q => ∑' n, b n * q ^ n) :=
  factory_of_path (pgfSandwich hb0 hbs hb1 hq0 hq1) le_rfl hq1.le


/-- **NP Proposition 16** (p. 15), proved from Theorem 1 and Proposition 14(i),(ii):
`f(p) = H(p/(t-ε))` with `H(q) = ∑ aₙ (t-ε)ⁿ qⁿ` a pgf factory, and `p ↦ p/(t-ε)` by
Proposition 15. -/
theorem prop16_proved (hT1 : NP_Thm1) (hMul : NP_Prop14_mul) (hComp : NP_Prop14_comp) :
    NP_Prop16 := by
  intro a t ε ha ht0 ht1 hε hsum hlt
  rcases lt_or_ge (t - 2*ε) 0 with hneg | hnn
  · rw [Set.Icc_eq_empty (by linarith)]; exact sim_empty _
  set t' := t - ε with ht'
  have ht'0 : 0 < t' := by linarith
  have ht't : t' ≤ t := by linarith
  set q0 := (t - 2*ε) / t' with hq0
  have hq00 : 0 ≤ q0 := div_nonneg hnn ht'0.le
  have hq01 : q0 < 1 := by rw [hq0, div_lt_one ht'0]; linarith
  set b : ℕ → ℝ := fun n => a n * t' ^ n with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => mul_nonneg (ha n) (pow_nonneg ht'0.le n)
  have hble : ∀ n, b n ≤ a n * t ^ n := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'0.le ht't n) (ha n)
  have hbs : Summable b := Summable.of_nonneg_of_le hb0 hble hsum
  have hb1 : ∑' n, b n ≤ 1 := ((Summable.tsum_le_tsum hble hbs hsum).trans hlt.le)
  have hH := sim_pgf b hb0 hbs hb1 hq00 hq01
  have hS : Set.Icc 0 (t - 2*ε) ⊆ Set.Icc 0 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  -- the identity function
  set δ : ℕ → ℝ := fun n => if n = 1 then 1 else 0 with hδ
  have hδval : ∀ q : ℝ, ∑' n, δ n * q ^ n = q := by
    intro q
    rw [tsum_eq_single 1]
    · simp [hδ]
    · intro n hn; simp [hδ, hn]
  have hid0 := sim_pgf δ (fun n => by simp only [hδ]; split_ifs <;> norm_num)
    (summable_of_ne_finset_zero (s := {1}) fun n hn => by simp_all [hδ])
    (by rw [tsum_eq_single 1 (fun n hn => by simp [hδ, hn])]; simp [hδ])
    hnn (show t - 2*ε < 1 by linarith)
  have hid : Sim (Set.Icc 0 (t - 2*ε)) (fun p => p) := hid0.congr fun q _ => hδval q
  have hsc := sim_scale hT1 hMul hComp hS hid (fun p hp => hp.1) (a := 1/t') (by positivity)
    (ε := (1 - q0)/2) (by linarith) (fun p hp => by
      have : 1/t' * p ≤ q0 := by
        rw [hq0, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hp.2 ht'0.le
      linarith)
  have := hComp (Set.Icc 0 (t - 2*ε)) (Set.Icc 0 q0) _ (fun p => 1/t' * p) hS
    (fun x hx => ⟨hx.1, hx.2.trans hq01.le⟩) hH hsc (fun p hp => ⟨by
      have := hp.1; positivity, by
      rw [hq0, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hp.2 ht'0.le⟩)
  refine this.congr fun p _ => ?_
  congr 1; funext n
  simp only [hb]
  rw [mul_pow, ← mul_assoc, mul_assoc (a n), ← mul_pow]
  rw [show t' * (1 / t') = 1 by field_simp, one_pow, mul_one]

end AuxNP

theorem solution (a : ℕ → ℝ) (t ε : ℝ) (ha : ∀ n, 0 ≤ a n) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hε : 0 < ε) (hsum : Summable (fun n => a n * t ^ n))
    (hlt : ∑' n, a n * t ^ n < 1) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ Set.Icc 0 (t - 2*ε),
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (∑' n, a n * p ^ n) ∧
      factoryCost F p ≤ ENNReal.ofReal C :=
  AuxNP.prop16_proved np_double_factory np_factory_mul np_factory_comp a t ε ha ht0 ht1 hε
    hsum hlt
