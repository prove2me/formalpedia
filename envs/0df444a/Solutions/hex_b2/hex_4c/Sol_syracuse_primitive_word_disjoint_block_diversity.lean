-- Prove2me | solution 1 for syracuse_primitive_word_disjoint_block_diversity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T08:27:24.675548+00:00
-- url     : https://prove2.me/submissions/450be15c-d5cc-4f5b-a42c-2718d4bede88

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation
import Theorems.hex_c0.hex_df.Thm_syracuse_affine_block_diversity

/-!
# A lap of the reduced numerator orbit

The reference cut is any cut with the common small height bound.
Only periodically indexed positive exponents and integer rows enter
the finite estimates.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Exact positive rows over a single lap, extended periodically. -/
structure Cycle where
  /-- The period of the word. -/
  p : ℕ
  /-- Positive additive term in the rows. -/
  K : ℕ
  /-- A height bound in bits for the reference cut. -/
  B : ℕ
  /-- Periodic letters. -/
  e : ℕ → ℕ
  /-- Periodic numerators. -/
  X : ℕ → ℕ
  /-- Nonempty lap. -/
  hp : 0 < p
  /-- Positive denominator. -/
  hK : 0 < K
  /-- All exponents are positive. -/
  he : ∀ i, 0 < e i
  /-- Positive numerators. -/
  hx : ∀ i, 0 < X i
  /-- All numerators have the same odd parity. -/
  hodd : ∀ i, X i % 2 ≠ 0
  /-- Periodicity of the exponents. -/
  ep : ∀ i, e (i+p) = e i
  /-- Periodicity of the numerators. -/
  xp : ∀ i, X (i+p) = X i
  /-- Low reference cut. -/
  hlow : X 0 + K ≤ 2^B
  /-- Exact one-row relation. -/
  row : ∀ i, 2^e i * X (i+1) = 3 * X i + K
  /-- Distinctness of numerators at a proper lag. -/
  hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)

namespace Cycle

/-- Changed sources over one lap. -/
def changes (C : Cycle) (t : ℕ) : Finset ℕ :=
  (Finset.range C.p).filter fun i => C.e i ≠ C.e (i+t)

/-- Number of changed letters under a translation. -/
def d (C : Cycle) (t : ℕ) : ℕ := (C.changes t).card

/-- Letter sum of the specified cyclic interval. -/
def clock (C : Cycle) (a L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, C.e (a+i)

/-- Order of a translation of the positions. -/
def order (C : Cycle) (t : ℕ) : ℕ := C.p / Nat.gcd t C.p

end Cycle
end SyracuseRotation

/-!
# Data of successive returns of a rotation

The early convergents may be omitted. The positive error is the unit
of length and the ratio records the size of the preceding error.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- No nonzero multiple of this phase is an integer. -/
def aperiodic (α : ℝ) : Prop :=
  ∀ m l : ℤ, m ≠ 0 → (m : ℝ)*α ≠ l

/-- Consecutive signed convergents, indexed after the initial exceptional terms. -/
structure Returns (α : ℝ) where
  /-- Denominator. -/
  q : ℕ → ℤ
  /-- Numerator. -/
  p : ℕ → ℤ
  /-- Alternating sign. -/
  s : ℕ → ℤ
  /-- Absolute error. -/
  e : ℕ → ℝ
  /-- Ratio of previous to current error. -/
  r : ℕ → ℝ
  /-- Partial quotient. -/
  k : ℕ → ℕ
  /-- Positive denominators. -/
  hq : ∀ n, 0 < q n
  /-- Positive partial quotients. -/
  hk : ∀ n, 1 ≤ k n
  /-- The remaining term in the denominator recursion is positive. -/
  hQ : ∀ n, (k n : ℤ)*q n < q (n+1)
  /-- Allowed signs. -/
  hs : ∀ n, s n = 1 ∨ s n = -1
  /-- Errors alternate in sign. -/
  hflip : ∀ n, s (n+1) = -s n
  /-- Unimodularity. -/
  hdet : ∀ n, q n*p (n+1)-q (n+1)*p n = 1 ∨ q n*p (n+1)-q (n+1)*p n = -1
  /-- A signed integer approximation. -/
  heq : ∀ n, (q n : ℝ)*α-p n = (s n : ℝ)*e n
  /-- Positive errors. -/
  he : ∀ n, 0 < e n
  /-- The previous error exceeds the current one. -/
  hr : ∀ n, 1 < r n
  /-- Euclidean recursion for consecutive errors. -/
  hfold : ∀ n, r n * e n = (k n : ℝ)*e n + e (n+1)
  /-- The previous error at the next scale. -/
  hnext : ∀ n, r (n+1) * e (n+1) = e n
  /-- Smaller multiples cannot return inside the previous error. -/
  hbest : ∀ n (m l : ℤ), 0 < m → m < q n → r n * e n ≤ |(m : ℝ)*α-l|
  /-- The limiting width vanishes. -/
  hzero : Filter.Tendsto e Filter.atTop (nhds 0)
  /-- The denominators diverge. -/
  hinf : Filter.Tendsto q Filter.atTop Filter.atTop

/-- Signed comparison indices. The right endpoint is excluded for either sign. -/
def inBlock {α : ℝ} (T : Returns α) (n : ℕ) (j : ℤ) : Prop :=
  (T.s n = 1 ∧ 0 ≤ j ∧ j < T.q n) ∨
  (T.s n = -1 ∧ -T.q n ≤ j ∧ j < 0)

/-- A phase contributes an interior candidate at this rescaled position. -/
def visible {α : ℝ} (T : Returns α) (n : ℕ) (β x : ℝ) : Prop :=
  0 < x ∧ x < T.r n ∧ ∃ j l : ℤ, inBlock T n j ∧
    x * T.e n = β - (j : ℝ)*α - l

end SyracuseRotation

/-!
# Families of cyclic comparisons with a small initial height

A free ultrafilter fixes the limits of finitely many normalized quantities
at once. All inequalities in the individual laps are ordinary natural
number inequalities.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A single free ultrafilter used throughout the comparison. -/
noncomputable def tail : Ultrafilter ℕ := Ultrafilter.of atTop

/-- The filter of the chosen comparison sequence. -/
noncomputable abbrev along : Filter ℕ := tail

/-- Every ordinary tail condition holds along the comparison. -/
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

/-- A finite disjunction valid along the comparison has a persistent witness. -/
theorem stable_choice {ι : Type} [Finite ι] (P : ℕ → ι → Prop)
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i, ∀ᶠ n in along, P n i := by
  by_contra hneg
  have hn : ∀ i, ∀ᶠ n in along, ¬ P n i :=
    fun i => Ultrafilter.eventually_not.mpr (fun hi => hneg ⟨i, hi⟩)
  obtain ⟨n, ⟨i, hi⟩, hh⟩ := (h.and (Filter.eventually_all.mpr hn)).exists
  exact hh i hi

/-- A bounded real sequence has a limit along the comparison. -/
theorem along_limit (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ᶠ n in along, a ≤ f n ∧ f n ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f along (nhds x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (tail.map f) hf
  exact ⟨x, hx, h⟩

/-- Integer differences persist on taking real limits. -/
theorem integer_limit {f : ℕ → ℝ} {x : ℝ} (ht : Tendsto f along (nhds x))
    (hf : ∀ᶠ i in along, ∃ l : ℤ, f i = l) : ∃ l : ℤ, x = l := by
  by_contra h
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h' => h ⟨_, h'.symm⟩)
  have hm := (tendsto_order.mp ht).1 (⌊x⌋ : ℝ) hl
  have hn := (tendsto_order.mp ht).2 _ (Int.lt_floor_add_one x)
  obtain ⟨i, ⟨l, he⟩, hlo, hhi⟩ := (hf.and (hm.and hn)).exists
  rw [he] at hlo hhi
  have h₁ : ⌊x⌋ < l := by exact_mod_cast hlo
  have h₂ : l < ⌊x⌋ + 1 := by exact_mod_cast hhi
  omega

/-- A natural number expressed in units of the period. -/
noncomputable def Cycle.frac (C : Cycle) (i : ℕ) : ℝ := (i : ℝ) / C.p

/-- Additivity in the numerator of a normalized quantity. -/
theorem Cycle.frac_add (C : Cycle) (i j : ℕ) :
    C.frac (i+j) = C.frac i + C.frac j := by
  simp only [frac, Nat.cast_add, add_div]

/-- Multiplication by a natural coefficient before normalization. -/
theorem Cycle.frac_mul (C : Cycle) (i j : ℕ) :
    C.frac (i*j) = (i : ℝ) * C.frac j := by
  simp only [frac, Nat.cast_mul, mul_div_assoc]

/-- A normalized quantity is nonnegative. -/
theorem Cycle.frac_nonneg (C : Cycle) (i : ℕ) : 0 ≤ C.frac i := by
  unfold frac
  positivity

/-- The entire period has normalized size one. -/
theorem Cycle.frac_period (C : Cycle) : C.frac C.p = 1 :=
  div_self (by exact_mod_cast C.hp.ne' : (C.p : ℝ) ≠ 0)

/-- Strict order is preserved by normalization. -/
theorem Cycle.frac_lt (C : Cycle) {i j : ℕ} : C.frac i < C.frac j ↔ i < j := by
  unfold frac
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast C.hp : (0 : ℝ) < C.p)]
  exact Nat.cast_lt

/-- Weak order is preserved by normalization. -/
theorem Cycle.frac_le (C : Cycle) {i j : ℕ} : C.frac i ≤ C.frac j ↔ i ≤ j :=
  le_iff_le_iff_lt_iff_lt.mpr C.frac_lt

/-- Finitely many changed sources and their limiting phases and letters. -/
structure Family (d : ℕ) where
  /-- The laps. -/
  C : ℕ → Cycle
  /-- The proper shifts. -/
  t : ℕ → ℕ
  /-- Positions of the changed sources in one lap. -/
  b : ℕ → Fin d → ℕ
  /-- Limiting shift. -/
  α : ℝ
  /-- Limiting source positions. -/
  β : Fin d → ℝ
  /-- Limiting exponents at these positions. -/
  w : Fin d → ℝ
  /-- At most five labels. -/
  hd : d ≤ 5
  /-- Periods diverge. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The height budget divided by the period goes to zero. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Use the minimum as the initial state. -/
  hmin : ∀ i j, (C i).X 0 ≤ (C i).X j
  /-- Proper translation of each word. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- A uniform disagreement bound. -/
  hcount : ∀ i, (C i).d (t i) ≤ d
  /-- Labels cover all disagreements on one lap. -/
  hlist : ∀ i z, z < (C i).p → (C i).e z ≠ (C i).e (z+t i) → ∃ j, b i j = z
  /-- The labels are lap indices. -/
  hb : ∀ i j, b i j < (C i).p
  /-- Every fixed positive multiple is eventually a proper shift. -/
  horder : Tendsto (fun i => (C i).order (t i)) along atTop
  /-- The coarse cyclic lag estimate at all proper shifts. -/
  hlag : ∀ i s, 0 < s → s < (C i).p →
    (C i).p ≤ 2^((C i).d s) * ((C i).B + min s ((C i).p-s))
  /-- The positive-mass estimate at the chosen shift. -/
  hlarge : ∀ i M, (∀ z < (C i).p, (C i).e z ≤ M) →
    (C i).p ≤ 32 * ((C i).B + 5*M)
  /-- The shift phase converges. -/
  htend : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- The changed positions converge. -/
  hpos : ∀ j, Tendsto (fun i => (C i).frac (b i j)) along (nhds (β j))
  /-- The normalized letters at the changed positions converge. -/
  hmass : ∀ j, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds (w j))

/-- A point of the rotation orbit of the origin. -/
def anchored (α β : ℝ) : Prop := ∃ h l : ℤ, β = (h : ℝ)*α+l

end SyracuseRotation

/-!
# Dimensions of dyadic monomial spaces

The clock exponents are sequences. No independence of the clocks
is needed. All dimensions are taken over the rationals.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

/-- Sequence germs over the comparison filter. -/
abbrev Scalar := Germ along ℚ

/-- Pointwise operations followed by passage to the comparison filter. -/
def sample : (ℕ → ℚ) →+* Scalar := Germ.coeRingHom along

/-- A positive or zero integer sequence viewed as a rational germ. -/
def natSeq (x : ℕ → ℕ) : Scalar := sample fun n => (x n : ℚ)

/-- A signed integer sequence viewed as a rational germ. -/
def intSeq (z : ℕ → ℤ) : Scalar := sample fun n => (z n : ℚ)

/-- Products of integer sequences give products of germs. -/
theorem natSeq_mul (x y : ℕ → ℕ) :
    natSeq (fun n => x n * y n) = natSeq x * natSeq y := by
  unfold natSeq
  rw [← map_mul]
  congr 1
  ext n
  simp

/-- Addition of integer sequences gives addition of germs. -/
theorem natSeq_add (x y : ℕ → ℕ) :
    natSeq (fun n => x n + y n) = natSeq x + natSeq y := by
  unfold natSeq
  rw [← map_add]
  congr 1
  ext n
  simp

/-- Pointwise distinct sequences give different germs. -/
theorem natSeq_ne {x y : ℕ → ℕ} (h : ∀ n, x n ≠ y n) : natSeq x ≠ natSeq y := by
  intro he
  have hh : ∀ᶠ n in along, (x n : ℚ) = (y n : ℚ) := Germ.coe_eq.mp he
  obtain ⟨n, hn⟩ := hh.exists
  exact h n (by exact_mod_cast hn)

/-- Multiplicities of the dyadic generators in a box of radius q. -/
abbrev Powers (ι : Type) (q : ℕ) := ι → Fin (q+1)

variable {ι : Type} [Fintype ι] (g : ι → ℕ → ℕ) {q Q : ℕ}

/-- Exponent of a monomial in the dyadic clocks. -/
def degree (e : Powers ι q) (n : ℕ) := ∑ j, (e j : ℕ) * g j n

/-- The corresponding power of two in the comparison field. -/
def mono (e : Powers ι q) : Scalar := natSeq fun n => 2 ^ degree g e n

/-- All dyadic translates of bounded multiplicity, followed by linear span. -/
def box (q : ℕ) : Submodule ℚ Scalar :=
  span ℚ (Set.range fun e : Powers ι q => mono g e)

/-- The box is spanned by a finite list of translates. -/
instance box_finite (q : ℕ) : FiniteDimensional ℚ (box g q) := by
  classical
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Dimension of the space of translates. -/
def dimBox (q : ℕ) : ℕ := finrank ℚ (box g q)

/-- The unit belongs to every box. -/
theorem one_mem_box (q : ℕ) : (1 : Scalar) ∈ box g q := by
  refine subset_span ⟨fun _ => 0, ?_⟩
  unfold mono natSeq
  simp only [degree, Fin.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, Nat.cast_one]
  exact map_one sample

/-- A box has positive rational dimension. -/
theorem dimBox_pos (q : ℕ) : 0 < dimBox g q := by
  have hn : box g q ≠ ⊥ := by
    intro he
    have h := one_mem_box g q
    rw [he, Submodule.mem_bot] at h
    exact one_ne_zero h
  exact Nat.pos_of_ne_zero fun h => hn (Submodule.finrank_eq_zero.mp h)

/-- Counting multiplicities gives a polynomial dimension bound. -/
theorem dimBox_le (q : ℕ) : dimBox g q ≤ (q+1) ^ Fintype.card ι := by
  classical
  have h : dimBox g q ≤ Fintype.card (Powers ι q) :=
    finrank_range_le_card (R := ℚ) (fun e : Powers ι q => mono g e)
  simpa only [Powers, Fintype.card_fun, Fintype.card_fin] using h

/-- A monomial stays available at all larger radii. -/
theorem mono_lift (e : Powers ι q) (h : q ≤ Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e := by
  exact ⟨fun j => (e j).castLE (Nat.succ_le_succ h), rfl⟩

/-- Multiplying by one clock costs one extra unit of radius. -/
theorem mono_mul (e : Powers ι q) (i : ι) (h : q < Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e * natSeq (fun n => 2 ^ g i n) := by
  classical
  let e' : Powers ι Q := fun j =>
    ⟨(e j : ℕ) + if j = i then 1 else 0, by have := (e j).isLt; split <;> omega⟩
  refine ⟨e', ?_⟩
  unfold mono
  rw [← natSeq_mul]
  congr 1
  ext n
  have he : degree g e' n = degree g e n + g i n := by
    simp [degree, e', add_mul, Finset.sum_add_distrib, ite_mul]
  rw [he, pow_add]

/-- Monomial heights are uniformly bounded when each clock is bounded. -/
theorem degree_le (e : Powers ι q) (n c : ℕ) (hc : ∀ i, g i n ≤ c) :
    degree g e n ≤ Fintype.card ι * (q * c) := by
  calc
    _ ≤ ∑ _ : ι, q * c :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt_succ (e i).isLt) (hc i)
    _ = _ := by simp

/-- A nonzero germ preserves the dimension of a box under multiplication. -/
theorem dimBox_mul (q : ℕ) {x : Scalar} (hx : x ≠ 0) :
    finrank ℚ (span ℚ (Set.range fun e : Powers ι q => x * mono g e)) = dimBox g q := by
  let f := LinearMap.mulLeft ℚ x
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hx h
  have h := ((box g q).equivMapOfInjective f hf).finrank_eq
  unfold box at h
  rw [map_span, ← Set.range_comp] at h
  exact h.symm

/-- Polynomial growth forces a small relative jump at some radius. -/
private theorem short_step (d : ℕ → ℕ) (a r : ℕ)
    (h0 : 0 < d 0) (hd : ∀ n, d n ≤ (n+1)^a) :
    ∃ k, 6 * d (k+r) ≤ 7 * d k := by
  let ρ : ℝ := 7 / 6
  have hr : 1 < ρ := by norm_num [ρ]
  have hr0 : 0 < ρ := zero_lt_one.trans hr
  by_contra! hn
  have hpow (n : ℕ) : ρ^n ≤ (d (n*r) : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_mul]
      exact_mod_cast h0
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul]
      have hh : 7 * (d (n*r) : ℝ) < 6 * (d (n*r+r) : ℝ) := by
        exact_mod_cast hn (n*r)
      apply (mul_le_mul_of_nonneg_left ih hr0.le).trans
      unfold ρ
      linarith
  let C := ((r : ℝ) + 1)^a
  have hC : 0 < C := by unfold C; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt a hr
  obtain ⟨n, hnear⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp ht).2 (1 / (C*ρ)) (by positivity))
  have hsmall : (((n+1 : ℕ) : ℝ)^a)*C < ρ^n := by
    have h := (div_lt_div_iff₀ (pow_pos hr0 _) (mul_pos hC hr0)).mp
      (hnear (n+1) (Nat.le_succ n))
    rwa [← mul_assoc, one_mul, pow_succ, mul_lt_mul_iff_left₀ hr0] at h
  have hbound : d (n*r) ≤ (n+1)^a * (r+1)^a :=
    (hd _).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _)
  have hle : (d (n*r) : ℝ) ≤ (((n+1 : ℕ) : ℝ)^a)*C := by
    unfold C
    exact_mod_cast hbound
  exact (not_lt_of_ge ((hpow n).trans hle)) hsmall

/-- There is a radius with at most one sixth relative expansion over r steps. -/
theorem dimBox_growth (r : ℕ) :
    ∃ k, 6 * dimBox g (k+r) ≤ 7 * dimBox g k :=
  short_step (dimBox g) (Fintype.card ι) r (dimBox_pos g 0) (dimBox_le g)

end

end SyracuseQuotient

/-!
# Affine types along a run of disjoint blocks
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient

/-- A finite run with distinct states and a bounded number of affine maps. -/
structure Run (d h N g : ℕ) where
  /-- The state at each cut. -/
  x : ℕ → ℕ
  /-- The type used at each step. -/
  w : ℕ → Fin d
  /-- Dyadic clock for each type. -/
  u : Fin d → ℕ
  /-- Additive term for each type. -/
  M : Fin d → ℕ
  /-- All additive terms are positive. -/
  pos : ∀ a, 0 < M a
  /-- The state is a positive integer. -/
  hx : ∀ i, i ≤ N → 0 < x i
  /-- Heights grow at most one bit per letter. -/
  bound : ∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)
  /-- The sampled cuts are distinct. -/
  distinct : ∀ i j, i ≤ N → j ≤ N → i ≠ j → x i ≠ x j
  /-- Block recurrence. -/
  step : ∀ i, i < N → 2 ^ u (w i) * x (i+1) = 3 ^ g * x i + M (w i)

/-- An infinite run of germs with fixed type labels and uniform height bounds. -/
structure Stream (d : ℕ) where
  /-- Block lengths. -/
  g : ℕ → ℕ
  /-- The length goes to infinity. -/
  hg : ∀ n, n+1 ≤ g n
  /-- Common height coefficient for the maps. -/
  C : ℕ
  /-- Starting height coefficient. -/
  h : ℕ
  /-- The state sequences. -/
  x : ℕ → ℕ → ℕ
  /-- One label per position along the filter. -/
  w : ℕ → Fin d
  /-- Clock sequences. -/
  u : Fin d → ℕ → ℕ
  /-- Offset sequences. -/
  M : Fin d → ℕ → ℕ
  /-- Positive offsets. -/
  pos : ∀ a n, 0 < M a n
  /-- Positive states. -/
  hx : ∀ i n, 0 < x i n
  /-- State height bound. -/
  bound : ∀ i n, x i n ≤ 2 ^ ((h+i)*g n)
  /-- Clock bound. -/
  hu : ∀ a n, u a n ≤ C * g n
  /-- Offset bound. -/
  hM : ∀ a n, M a n ≤ 2 ^ (C * g n)
  /-- Distinct germs. -/
  inj : Function.Injective (fun i => natSeq (x i))
  /-- Every fixed step satisfies the required relation along the filter. -/
  step : ∀ i, ∀ᶠ n in along,
    2 ^ u (w i) n * x (i+1) n = 3 ^ g n * x i n + M (w i) n

end SyracuseVocab

/-!
# Representatives of a finite list of labels
-/

set_option autoImplicit false

namespace SyracuseVocab

/-- Every label in a bounded collection can be read at a chosen index. -/
theorem representatives {α : Type} [DecidableEq α] (d N : ℕ) (hN : 0 < N) (f : ℕ → α)
    (hcard : ((Finset.range N).image f).card ≤ d) :
    ∃ tag : ℕ → Fin d, ∃ rep : Fin d → Fin N, ∀ i, i < N → f (rep (tag i)).val = f i := by
  classical
  let words := (Finset.range N).image f
  have hcard' : Fintype.card words ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let tag (j : Fin N) : words := ⟨f j.val,
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.isLt)⟩
  let label (j : Fin N) : Fin d := embed (tag j)
  let tagAt (j : ℕ) : Fin d := if hj : j < N then label ⟨j,hj⟩ else label ⟨0,hN⟩
  let rep (a : Fin d) : Fin N :=
    if h : ∃ j : Fin N, label j = a then Classical.choose h else ⟨0,hN⟩
  have hrep (j : Fin N) : label (rep (label j)) = label j := by
    have he : ∃ k : Fin N, label k = label j := ⟨j, rfl⟩
    dsimp only [rep]
    rw [dif_pos he]
    exact Classical.choose_spec he
  refine ⟨tagAt,rep,fun i hi => ?_⟩
  let j : Fin N := ⟨i,hi⟩
  rw [show tagAt i = label j from dif_pos hi]
  exact congrArg (fun a : words => a.val) (embed.injective (hrep j))

end SyracuseVocab

/-!
# Two tracks around a complete period

The inputs of block i carry index i+1 and its outputs carry index i.
The states and the offsets include the ternary multiplier for the
part of the lap already traversed backwards.
-/

set_option autoImplicit false

namespace SyracuseQuotient

/-- Paired integer equations with a common affine offset on each block. -/
structure Tracks (r p B : ℕ) where
  /-- Cumulative number of letters from the terminal cut. -/
  N : ℕ → ℕ
  /-- Ternary multiples of the states on the first track. -/
  X : ℕ → ℕ
  /-- Ternary multiples of the states on the second track. -/
  Y : ℕ → ℕ
  /-- First dyadic clock. -/
  u : Fin r → ℕ
  /-- Second dyadic clock. -/
  v : Fin r → ℕ
  /-- Common scaled affine offset. -/
  O : Fin r → ℕ
  /-- Excess of the smaller clock over the length. -/
  w : Fin r → ℕ
  /-- The empty segment. -/
  initial : N 0 = 0
  /-- A full period. -/
  terminal : N r = p
  /-- Successive segments are nested. -/
  ordered : Monotone N
  /-- Nonzero first state. -/
  first : 0 < X 0
  /-- Nonzero second state. -/
  second : 0 < Y 0
  /-- Small origin. -/
  low : X 0 ≤ 2 ^ B
  /-- Forward growth up to the other origin. -/
  rise : Y 0 * 2 ^ p ≤ 3 ^ p * 2 ^ B
  /-- Nonzero offsets. -/
  positive : ∀ i, 0 < O i
  /-- Recursion on the first track. -/
  left : ∀ i : Fin r, X (i.val+1) + O i = 2 ^ u i * X i.val
  /-- Recursion on the second track. -/
  right : ∀ i : Fin r, Y (i.val+1) + O i = 2 ^ v i * Y i.val
  /-- The first state carries its cumulative ternary power. -/
  ternaryX : ∀ j, j ≤ r → 3 ^ N j ∣ X j
  /-- The second state carries its cumulative ternary power. -/
  ternaryY : ∀ j, j ≤ r → 3 ^ N j ∣ Y j
  /-- The states of a proper translation are distinct. -/
  distinct : ∀ j, j ≤ r → X j ≠ Y j
  /-- First clock bound. -/
  boundU : ∀ i, u i ≤ 6 * (p+B)
  /-- Second clock bound. -/
  boundV : ∀ i, v i ≤ 6 * (p+B)
  /-- The offset costs at most its length charge and excess. -/
  offset : ∀ i : Fin r, O i ≤ 3 ^ N (i.val+1) * 2 ^ (B+w i)
  /-- Total excess bound obtained by telescoping the pair maxima. -/
  budget : 2 ^ (p + ∑ i, w i) ≤ 3 ^ p * 2 ^ (r*B)

end SyracuseQuotient

/-!
# Affine transfers on a block

The offset omits the last clock letter. Positive letters bound the
offset by the excess of the clock over the length.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation

/-- The accumulated additive term when the powers of two are cleared. -/
def blockOffset (C : Cycle) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 3 * blockOffset C a l + C.K * 2 ^ C.clock a l

/-- The last letter adds to the clock of the preceding rows. -/
private theorem clock_succ (C : Cycle) (a l : ℕ) :
    C.clock a (l+1) = C.clock a l + C.e (a+l) := by
  simp only [Cycle.clock, Finset.sum_range_succ]

/-- Each letter spends at least one unit of clock. -/
theorem length_le_clock (C : Cycle) (a l : ℕ) : l ≤ C.clock a l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [clock_succ]
    have h := C.he (a+l)
    omega

/-- A whole block has a ternary multiplier and the accumulated offset. -/
theorem block_transfer (C : Cycle) (a l : ℕ) :
    2 ^ C.clock a l * C.X (a+l) = 3 ^ l * C.X a + blockOffset C a l := by
  induction l with
  | zero => simp [Cycle.clock, blockOffset]
  | succ l ih =>
    rw [clock_succ, pow_add, mul_assoc, show a+(l+1) = a+l+1 by omega, C.row]
    calc
      _ = 3 * (2 ^ C.clock a l * C.X (a+l)) + C.K * 2 ^ C.clock a l := by ring
      _ = _ := by rw [ih, blockOffset, pow_succ]; ring

/-- The offsets agree when all letters before the last agree. -/
theorem blockOffset_eq (C : Cycle) (a t l : ℕ)
    (h : ∀ j, j+1 < l → C.e (a+j) = C.e (a+j+t)) :
    blockOffset C a l = blockOffset C (a+t) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hclock : C.clock a l = C.clock (a+t) l := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.add_right_comm a t j]
      exact h j (by omega)
    rw [blockOffset, blockOffset, ih (fun j hj => h j (by omega)), hclock]

/-- A positive block has a positive offset. -/
theorem blockOffset_pos (C : Cycle) (a l : ℕ) (hl : 0 < l) :
    0 < blockOffset C a l := by
  cases l with
  | zero => omega
  | succ l =>
    rw [blockOffset]
    have h := C.hK
    positivity

/-- The excess clock bounds the additive offset and the terminal power. -/
private theorem blockOffset_add_pow_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l + C.K * 2 ^ C.clock a l ≤
      3 ^ l * C.K * 2 ^ (C.clock a l-l) := by
  induction l with
  | zero => simp [blockOffset, Cycle.clock]
  | succ l ih =>
    let u := C.clock a l
    let v := C.e (a+l)-1
    have hv : C.e (a+l) = v+1 := by dsimp [v]; have h := C.he (a+l); omega
    have hu : l ≤ u := length_le_clock C a l
    have hpow : (2 : ℕ) ^ (u+(v+1)) = 2^u * (2*2^v) := by
      rw [pow_add, pow_succ]
      ring
    have hp : 0 < (2 : ℕ)^v := by positivity
    have hM : 3 * blockOffset C a l ≤ (3 * blockOffset C a l) * 2^v :=
      Nat.le_mul_of_pos_right _ hp
    have hK : C.K*2^u ≤ (C.K*2^u)*2^v := Nat.le_mul_of_pos_right _ hp
    rw [blockOffset, clock_succ, hv]
    change 3 * blockOffset C a l + C.K * 2^u + C.K * 2^(u+(v+1)) ≤
      3^(l+1) * C.K * 2^(u+(v+1)-(l+1))
    rw [hpow, show u+(v+1)-(l+1) = u-l+v by omega]
    calc
      _ ≤ (3 * blockOffset C a l) * 2^v + (C.K*2^u)*2^v + C.K*(2^u*(2*2^v)) :=
        Nat.add_le_add_right (Nat.add_le_add hM hK) _
      _ = (3*2^v) * (blockOffset C a l + C.K*2^u) := by ring
      _ ≤ (3*2^v) * (3^l*C.K*2^(u-l)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ, pow_add]; ring

/-- The block offset is paid by its ternary multiplier and excess clock. -/
theorem blockOffset_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l ≤ 3 ^ l * C.K * 2 ^ (C.clock a l-l) :=
  (Nat.le_add_right _ _).trans (blockOffset_add_pow_le C a l)

/-- A common offset forces a dyadic divisor of the distinct input difference. -/
theorem pair_max_bound (l u v x y x' y' M : ℕ) (hn : x ≠ y)
    (hx : 2^u*x' = 3^l*x+M) (hy : 2^v*y' = 3^l*y+M) :
    2 ^ min u v ≤ max x y := by
  let d := (2 : ℕ)^min u v
  have hd₁ : d ∣ 3^l*x+M := by
    rw [← hx]
    exact (pow_dvd_pow 2 (min_le_left u v)).trans (dvd_mul_right _ _)
  have hd₂ : d ∣ 3^l*y+M := by
    rw [← hy]
    exact (pow_dvd_pow 2 (min_le_right u v)).trans (dvd_mul_right _ _)
  have hcop : Nat.Coprime d (3^l) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdiv : d ∣ max x y - min x y := by
    apply hcop.dvd_of_dvd_mul_left
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₂ hd₁
    · rw [max_eq_left h, min_eq_right h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₁ hd₂
  have hpos : 0 < max x y - min x y := by omega
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.sub_le _ _)

end SyracuseQuotient

/-!
# Affine types of cyclic blocks

A block word specifies the clock and the offset. Consecutive disjoint
blocks that have not completed a lap give a run of distinct cuts.
-/

set_option autoImplicit false

namespace SyracuseVocab

open SyracuseRotation SyracuseQuotient

/-- A positive affine row increases the lifted state by at most a factor of two. -/
private theorem cycle_row_height (C : Cycle) (i : ℕ) :
    C.X (i+1)+C.K ≤ 2*(C.X i+C.K) := by
  have he : (2 : ℕ)^1 ≤ 2^C.e i := Nat.pow_le_pow_right (by decide) (C.he i)
  rw [pow_one] at he
  have he' := Nat.mul_le_mul_right (C.X (i+1)) he
  rw [C.row] at he'
  omega

/-- A forward interval spends at most one bit per row above its initial lifted height. -/
theorem cycle_height (C : Cycle) (a i : ℕ) :
    C.X (a+i)+C.K ≤ 2^i*(C.X a+C.K) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ ≤ 2*(C.X (a+i)+C.K) := by rw [← Nat.add_assoc]; exact cycle_row_height C (a+i)
      _ ≤ 2*(2^i*(C.X a+C.K)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- The word of a cyclic block is listed in forward order. -/
def cycleBlock (C : Cycle) (a g : ℕ) : List ℕ :=
  List.ofFn fun i : Fin g => C.e (a+i.val)

/-- Equal block words determine equal clocks and offsets. -/
private theorem cycleBlock_data (C : Cycle) (a b g : ℕ)
    (h : cycleBlock C a g = cycleBlock C b g) :
    C.clock a g = C.clock b g ∧ blockOffset C a g = blockOffset C b g := by
  have he (i : ℕ) (hi : i < g) : C.e (a+i) = C.e (b+i) :=
    congrFun (List.ofFn_injective h) (⟨i, hi⟩ : Fin g)
  refine ⟨Finset.sum_congr rfl (fun i hi => he i (Finset.mem_range.mp hi)), ?_⟩
  rcases le_total a b with hab | hba
  · have h' := blockOffset_eq C a (b-a) g (fun j hj => by
      rw [Nat.add_right_comm a j (b-a), Nat.add_sub_of_le hab]
      exact he j (by omega))
    rwa [Nat.add_sub_of_le hab] at h'
  · have h' := blockOffset_eq C b (a-b) g (fun j hj => by
      rw [Nat.add_right_comm b j (a-b), Nat.add_sub_of_le hba]
      exact (he j (by omega)).symm)
    rw [Nat.add_sub_of_le hba] at h'
    exact h'.symm

/-- The cuts of consecutive blocks are different before their lengths cover a lap. -/
private theorem cycle_block_distinct (C : Cycle) (t N g : ℕ) (hg : 0 < g)
    (hp : N*g < C.p) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) :
    C.X (t+i*g) ≠ C.X (t+j*g) := by
  have aux (u v : ℕ) (huv : u < v) (hv : v ≤ N) :
      C.X (t+u*g) ≠ C.X (t+v*g) := by
    have hpos : 0 < (v-u)*g := Nat.mul_pos (Nat.sub_pos_of_lt huv) hg
    have hlt : (v-u)*g < C.p :=
      (Nat.mul_le_mul_right g ((Nat.sub_le _ _).trans hv)).trans_lt hp
    have he : t+u*g+(v-u)*g = t+v*g := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le huv.le]
    simpa only [he] using C.hneq (t+u*g) ((v-u)*g) hpos hlt
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h hj
  · exact (aux j i h hi).symm

/-- A sequence of disjoint blocks exceeds an impossible affine vocabulary size. -/
theorem cycle_block_count (C : Cycle) (d h N g t : ℕ) (hN : 0 < N) (hg : 0 < g)
    (hp : N*g < C.p) (hstart : C.X t+C.K ≤ 2^(h*g)) (hempty : IsEmpty (Run d h N g)) :
    d < ((Finset.range N).image fun j => cycleBlock C (t+j*g) g).card := by
  by_contra! hcard
  obtain ⟨tag, rep, hrep⟩ := representatives d N hN (fun j => cycleBlock C (t+j*g) g) hcard
  let R : Run d h N g := {
    x := fun i => C.X (t+i*g)
    w := tag
    u := fun a => C.clock (t+(rep a).val*g) g
    M := fun a => blockOffset C (t+(rep a).val*g) g
    pos := fun _ => blockOffset_pos C _ _ hg
    hx := fun _ _ => C.hx _
    bound := fun i _ => by
      calc
        C.X (t+i*g) ≤ C.X (t+i*g)+C.K := Nat.le_add_right _ _
        _ ≤ 2^(i*g)*(C.X t+C.K) := cycle_height C t (i*g)
        _ ≤ 2^(i*g)*2^(h*g) := Nat.mul_le_mul_left _ hstart
        _ = 2^((h+i)*g) := by rw [← pow_add, Nat.add_mul, Nat.add_comm (h*g)]
    distinct := fun i j hi hj hij => cycle_block_distinct C t N g hg hp i j hi hj hij
    step := fun i hi => by
      obtain ⟨hc, ho⟩ := cycleBlock_data C _ _ g (hrep i hi)
      rw [hc, ho, Nat.succ_mul, ← Nat.add_assoc]
      exact block_transfer C (t+i*g) g
  }
  exact hempty.false R

end SyracuseVocab

/-!
# Cyclic differences of words

The number of disagreements and the sum of positive letter differences are
independent of the starting cut and symmetric under reversal of the lag.
The positive differences control the gain of every shifted prefix within a lap.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The letter at a periodically extended index, with default zero for the empty word. -/
def letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- Whether the letters at an index and its translate by the lag differ. -/
def differs (w : List ℕ) (t i : ℕ) : Bool := decide (letter w i ≠ letter w (i+t))

/-- The number of disagreements between the word and its translate by the lag. -/
def distance (w : List ℕ) (t : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => differs w t i)).card

/-- The sum over one lap of the positive differences from shifting by the lag. -/
def mass (w : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w.length, (letter w (i+t) - letter w i)

private theorem letter_period (w : List ℕ) (i : ℕ) :
    letter w (i + w.length) = letter w i := by
  simp only [letter, Nat.add_mod_right]

private theorem sum_period (p a : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i + p) = f i) :
    (∑ i ∈ Finset.range p, f (a + i)) = ∑ i ∈ Finset.range p, f i := by
  have ha : (∑ i ∈ Finset.range (a + p), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range p, f (a + i) := by
    rw [Finset.sum_range_add]
  have hp : (∑ i ∈ Finset.range (p + a), f i) =
      (∑ i ∈ Finset.range p, f i) + ∑ i ∈ Finset.range a, f i := by
    rw [Finset.sum_range_add]
    simp only [Nat.add_comm p, hf]
  rw [Nat.add_comm p a, ha] at hp
  omega

/-- The disagreement count over a lap is independent of its starting cut. -/
theorem distance_translate (w : List ℕ) (t a : ℕ) :
    ((Finset.range w.length).filter (fun i => differs w t (a+i))).card = distance w t := by
  unfold distance
  simp only [Finset.card_filter]
  refine sum_period w.length a (fun i => if differs w t i then 1 else 0) ?_
  intro i
  have h : differs w t (i + w.length) = differs w t i := by
    unfold differs
    rw [Nat.add_right_comm i w.length t, letter_period, letter_period]
  exact congrArg (fun b : Bool => if b then 1 else 0) h

/-- The positive difference sum over a lap is independent of its starting cut. -/
theorem mass_translate (w : List ℕ) (t a : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w (a+i+t) - letter w (a+i))) = mass w t := by
  unfold mass
  refine sum_period w.length a (fun i => letter w (i + t) - letter w i) ?_
  intro i
  simp only [Nat.add_right_comm i w.length t, letter_period]

/-- Complementary lags have the same disagreement count. -/
theorem distance_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    distance w (w.length-t) = distance w t := by
  have hdiff (i : ℕ) : differs w (w.length - t) (t + i) = differs w t i := by
    have hend : t + i + (w.length - t) = i + w.length := by omega
    unfold differs
    rw [hend, letter_period, Nat.add_comm t i]
    by_cases h : letter w i = letter w (i + t)
    · rw [h]
    · simp only [decide_eq_true h, decide_eq_true (Ne.symm h)]
  calc
    _ = ((Finset.range w.length).filter (fun i => differs w (w.length - t) (t + i))).card :=
      (distance_translate w (w.length - t) t).symm
    _ = _ := by simp only [hdiff, distance]

private theorem reverse_mass_eq (w : List ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t))) = mass w t := by
  have hsum : (∑ i ∈ Finset.range w.length, letter w (i + t)) =
      ∑ i ∈ Finset.range w.length, letter w i := by
    simpa only [Nat.add_comm t] using sum_period w.length t (letter w) (letter_period w)
  have hbalance : (∑ i ∈ Finset.range w.length,
      (letter w (i + t) + (letter w i - letter w (i + t)))) =
      ∑ i ∈ Finset.range w.length, (letter w i + (letter w (i + t) - letter w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum] at hbalance
  exact Nat.add_left_cancel hbalance

/-- Complementary lags have the same positive difference sum. -/
theorem mass_complement (w : List ℕ) (t : ℕ) (ht : t ≤ w.length) :
    mass w (w.length-t) = mass w t := by
  calc
    _ = ∑ i ∈ Finset.range w.length, (letter w (t + i + (w.length - t)) - letter w (t + i)) :=
      (mass_translate w (w.length - t) t).symm
    _ = ∑ i ∈ Finset.range w.length, (letter w i - letter w (i + t)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hend : t + i + (w.length - t) = i + w.length := by omega
      rw [hend, letter_period, Nat.add_comm t i]
    _ = _ := reverse_mass_eq w t

/-- Every disagreement contributes at least one to the sum of absolute differences. -/
theorem twice_mass (w : List ℕ) (t : ℕ) : distance w t ≤ 2 * mass w t := by
  calc
    distance w t ≤ ∑ i ∈ Finset.range w.length,
        ((letter w (i + t) - letter w i) + (letter w i - letter w (i + t))) := by
      unfold distance
      rw [Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : letter w i = letter w (i + t)
      · simp [differs, h]
      · simp only [differs, decide_eq_true_eq, if_pos h]
        omega
    _ = 2 * mass w t := by
      rw [Finset.sum_add_distrib, reverse_mass_eq, ← mass, two_mul]

private theorem list_sum_eq_index_sum (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private theorem sum_rotate_take {w : List ℕ} (hp : 0 < w.length) (a : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : ((w.rotate a).take k).sum = ∑ i ∈ Finset.range k, letter w (a + i) := by
  have hlen : ((w.rotate a).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < ((w.rotate a).take k).length := by rw [hlen]; exact Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ 0 hi', List.getElem_take]
  simp only [letter, List.getElem_rotate, Nat.add_comm i a,
    List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]

/-- Shifting a prefix of length at most one lap increases its sum by at most the positive mass. -/
theorem shifted_prefix (w : List ℕ) (a t k : ℕ) (hk : k ≤ w.length) :
    ((w.rotate (a+t)).take k).sum ≤ ((w.rotate a).take k).sum + mass w t := by
  by_cases hp : 0 < w.length
  · rw [sum_rotate_take hp (a + t) hk, sum_rotate_take hp a hk]
    calc
      _ ≤ ∑ i ∈ Finset.range k,
          (letter w (a + i) + (letter w (a + i + t) - letter w (a + i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.add_right_comm a t i]
        omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← mass_translate w t a]
        apply Nat.add_le_add_left
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun _ _ _ => Nat.zero_le _)
  · have hk0 : k = 0 := by omega
    subst k
    simp

end SyracuseLag

/-!
# Integer numerators for an affine orbit

The gcd of the initial affine constant and the power gap divides every
rotated constant. Dividing by that gcd gives odd integer states with a
common additive term equal to the reduced denominator.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The affine constant of two successive words is obtained by composing their rows. -/
private theorem append_affine_constant (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
    rw [ih, pow_add, pow_add]
    ring

/-- Moving the first letter to the end gives the exact row for the affine constants. -/
private theorem rotate_one_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hg : 3 ^ u.length < 2 ^ u.sum) :
    2 ^ u.head! * syracuseAffineConstant (u.rotate 1) =
      3 * syracuseAffineConstant u + (2 ^ u.sum - 3 ^ u.length) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have hbalance :
        2 ^ a * syracuseAffineConstant ((a :: v).rotate 1) + 3 ^ (a :: v).length =
          3 * syracuseAffineConstant (a :: v) + 2 ^ (a :: v).sum := by
      simp only [List.rotate_cons_succ, List.rotate_zero, append_affine_constant,
        List.sum_cons, List.length_cons, syracuseAffineConstant,
        List.length_nil, pow_zero, mul_zero, add_zero]
      rw [pow_add, pow_succ]
      ring
    simp only [List.head!_cons]
    omega

/-- The letter at any cyclic cut is the head of its rotation. -/
private theorem head_cyclic_letter (w : List ℕ) (hp : 0 < w.length) (i : ℕ) :
    (w.rotate i).head! = letter w i := by
  have hi := Nat.mod_lt i hp
  rw [← List.rotate_mod w i, List.head!_eq_head?_getD, List.head?_rotate hi,
    List.getElem?_eq_getElem hi, letter, List.getD_eq_getElem w 0 hi]
  rfl

/-- The first affine term is odd and the later terms are even. -/
private theorem odd_affine_constant (u : List ℕ) (hu : u ≠ [])
    (hpos : ∀ a ∈ u, 0 < a) : Odd (syracuseAffineConstant u) := by
  cases u with
  | nil => contradiction
  | cons a v =>
    have ha := hpos a List.mem_cons_self
    change Odd (3 ^ v.length + 2 ^ a * syracuseAffineConstant v)
    exact ((by decide : Odd (3 : ℕ)).pow).add_even
      ((even_two.pow_of_ne_zero ha.ne').mul_right _)

/-- The positive power gap is odd. -/
private theorem odd_affine_gap (w : List ℕ) (hg : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : w.sum ≠ 0 := by
    intro h
    rw [h, pow_zero] at hg
    have hthree : 0 < (3 : ℕ) ^ w.length := by positivity
    omega
  rw [Nat.odd_sub' hg.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero hsum)

/-- An odd cofactor uniquely determines the exponent in a power-of-two factorization. -/
private theorem odd_cofactor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- The reduced numerators of a primitive affine word are distinct odd periodic
states with a common additive term in the exact rows. -/
theorem scaled_orbit (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hprim : ∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w)
    (hg : 3^w.length < 2^w.sum) :
    let D := 2 ^ w.sum - 3 ^ w.length
    let g := Nat.gcd D (syracuseAffineConstant w)
    let K := D / g
    ∃ X : ℕ → ℕ, 0 < g ∧ 0 < K ∧ g * K = D ∧
      (∀ i, g * X i = syracuseAffineConstant (w.rotate i)) ∧
      (∀ i, X (i+w.length) = X i) ∧
      (∀ i, X i % 2 ≠ 0) ∧
      (∀ i, 2 ^ (letter w i) * X (i+1) = 3 * X i + K) ∧
      (∀ i t, 0 < t → t < w.length → X i ≠ X (i+t)) := by
  intro D g K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hg
  have hp := List.length_pos_iff.mpr hw
  have hD : 0 < D := Nat.sub_pos_of_lt hg
  have hgd : g ∣ D := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hfactorD : g * K = D := Nat.mul_div_cancel' hgd
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hfactorD
    omega
  have hgodd : Odd g :=
    (Nat.odd_mul.mp (show Odd (g * K) by rw [hfactorD]; exact odd_affine_gap w hg)).1
  have hconst (i : ℕ) :
      2 ^ letter w i * syracuseAffineConstant (w.rotate (i+1)) =
        3 * syracuseAffineConstant (w.rotate i) + D := by
    have hsum := (List.rotate_perm w i).sum_eq
    have hr := rotate_one_affine_constant (w.rotate i) (by simpa using hw)
      (by simpa only [List.length_rotate, hsum] using hg)
    simpa only [head_cyclic_letter w hp i, List.rotate_rotate, List.length_rotate, hsum] using hr
  have hdvd (i : ℕ) : g ∣ syracuseAffineConstant (w.rotate i) := by
    induction i with
    | zero => simpa only [List.rotate_zero] using Nat.gcd_dvd_right D (syracuseAffineConstant w)
    | succ i ih =>
      have h := dvd_add (dvd_mul_of_dvd_right ih 3) hgd
      rw [← hconst i] at h
      exact (hgodd.coprime_two_right.pow_right _).dvd_of_dvd_mul_left h
  let X (i : ℕ) := syracuseAffineConstant (w.rotate i) / g
  have hfactor (i : ℕ) : g * X i = syracuseAffineConstant (w.rotate i) :=
    Nat.mul_div_cancel' (hdvd i)
  have hperiod (i : ℕ) : X (i+w.length) = X i := by
    unfold X
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  have hodd (i : ℕ) : X i % 2 ≠ 0 := by
    have h := odd_affine_constant (w.rotate i) (by simpa using hw)
      (fun a ha => hpos a (List.mem_rotate.mp ha))
    rw [← hfactor i] at h
    rw [Nat.odd_iff.mp (Nat.odd_mul.mp h).2]
    decide
  have hstep (i : ℕ) : 2 ^ letter w i * X (i+1) = 3 * X i + K := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      _ = 2 ^ letter w i * (g * X (i+1)) := by ring
      _ = 3 * (g * X i) + g * K := by rw [hfactor, hfactor, hfactorD]; exact hconst i
      _ = _ := by ring
  have hnext {i j : ℕ} (he : X i = X j) :
      letter w i = letter w j ∧ X (i+1) = X (j+1) := by
    apply odd_cofactor_unique
      (fun h => hodd (i+1) (Nat.mod_eq_zero_of_dvd h))
      (fun h => hodd (j+1) (Nat.mod_eq_zero_of_dvd h))
    rw [hstep i, hstep j, he]
  refine ⟨X, hgpos, hKpos, hfactorD, hfactor, hperiod, hodd, hstep, ?_⟩
  intro i t ht hlt he
  have hstates (k : ℕ) : X (i+k) = X (i+t+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih => simpa only [Nat.add_assoc] using (hnext ih).2
  have hrot : w.rotate i = w.rotate (i+t) := by
    apply List.ext_getElem (by simp only [List.length_rotate])
    intro k _ _
    have h := (hnext (hstates k)).1
    simp only [letter, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at h
    simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k (i+t)] using h
  apply hprim t ht hlt
  apply List.rotate_injective i
  change (w.rotate t).rotate i = w.rotate i
  rw [List.rotate_rotate, Nat.add_comm t i]
  exact hrot.symm

end SyracuseLag

/-!
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Bounds on the dyadic gap

A lower bound on the logarithmic excess bounds the ratio of the dyadic
denominator to the gap between the dyadic and ternary powers.
-/

namespace SyracuseFactors

/-- An excess above `1 / M` bounds the dyadic power by `M + 1` times the gap. -/
private theorem power_le_of_excess (H p M : ℕ) (hg : 3 ^ p < 2 ^ H) (hM : 0 < M)
    (hsep : (1 : ℝ) / (M : ℝ) < SyracuseCapacity.excess H p) :
    2 ^ H ≤ (M + 1) * (2 ^ H - 3 ^ p) := by
  have htwo : (0 : ℝ) < 2 ^ H := by positivity
  have hthree : (0 : ℝ) < 3 ^ p := by positivity
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : Real.log ((2 : ℝ) ^ H / 3 ^ p) = SyracuseCapacity.excess H p := by
    rw [SyracuseCapacity.excess, Real.log_div htwo.ne' hthree.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos htwo hthree)
  rw [hlog] at hle
  have hratio : (1 : ℝ) / M < ((2 : ℝ) ^ H - 3 ^ p) / 3 ^ p := by
    rw [sub_div, div_self hthree.ne']
    exact hsep.trans_le hle
  have hreal : (3 : ℝ) ^ p < ((2 : ℝ) ^ H - 3 ^ p) * (M : ℝ) := by
    simpa only [one_mul] using (div_lt_div_iff₀ hMReal hthree).mp hratio
  have hcast : ((3 ^ p : ℕ) : ℝ) ≤ ((M * (2 ^ H - 3 ^ p) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      hreal.le
  have hnat : 3 ^ p ≤ M * (2 ^ H - 3 ^ p) := by exact_mod_cast hcast
  calc
    2 ^ H = (2 ^ H - 3 ^ p) + 3 ^ p := (Nat.sub_add_cancel hg.le).symm
    _ ≤ (2 ^ H - 3 ^ p) + M * (2 ^ H - 3 ^ p) := Nat.add_le_add_left hnat _
    _ = (M + 1) * (2 ^ H - 3 ^ p) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Bound the dyadic power in terms of the gap, using sharper bounds at small periods. -/
theorem dyadic_gap (H p : ℕ) (hp : 0 < p) (hg : 3 ^ p < 2 ^ H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    (p < 2 ^ 23 → 2 ^ H ≤ 2 ^ 24 * (2 ^ H - 3 ^ p)) ∧
    (p < 2 ^ 39 → 2 ^ H ≤ 2 ^ 42 * (2 ^ H - 3 ^ p)) ∧
    2 ^ H ≤ (2 ^ 101 * p ^ 75) * (2 ^ H - 3 ^ p) := by
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < SyracuseCapacity.excess H p :=
    (by positivity : 0 < 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75)).trans hsep
  refine ⟨?_, ?_, ?_⟩
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_second hpos (hsmall.trans_le (by decide))
    have h := power_le_of_excess H p 16000000 hg (by decide)
      (by simpa only [Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 16000000 + 1 ≤ 2 ^ 24))
  · intro hsmall
    have hsep' := SyracuseCapacity.excess_close hpos hsmall
    have h := power_le_of_excess H p (2 ^ 41) hg (by positivity)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsep')
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 2 ^ 41 + 1 ≤ 2 ^ 42))
  · have hM : 0 < (2 : ℕ) ^ 100 * p ^ 75 := by positivity
    have h := power_le_of_excess H p (2 ^ 100 * p ^ 75) hg hM
      (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsep)
    have hfactor : 2 ^ 100 * p ^ 75 + 1 ≤ 2 ^ 101 * p ^ 75 := by
      calc
        _ ≤ (2 : ℕ) ^ 100 * p ^ 75 + 2 ^ 100 * p ^ 75 := Nat.add_le_add_left hM _
        _ = _ := by rw [show (2 : ℕ) ^ 101 = 2 ^ 100 + 2 ^ 100 by rw [pow_succ, mul_two],
          Nat.add_mul]
    exact h.trans (Nat.mul_le_mul_right _ hfactor)

end SyracuseFactors

/-!
# Binary scale at a low cut of the affine word

The scale is logarithmic in the period. At small periods the two sharper
approximations avoid paying the general logarithm bound.
-/

set_option autoImplicit false

namespace SyracuseLag

/-- The number of bits charged for the period and the normalized power gap. -/
def origin_bits (p : ℕ) : ℕ :=
  let q := Nat.log 2 p
  if p < 2^23 then q + 25 else if p < 2^39 then q + 43 else 177 + 76*q

/-- A linear function of the binary logarithm stays below the stated fraction of the period. -/
private lemma wide_bits (q : ℕ) (hq : 39 ≤ q) :
    100 * (177 + 76*q) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    omega

/-- The base charge is small as soon as the period reaches the first candidate. -/
theorem origin_small (p : ℕ) (hp : 190537 ≤ p) : 100 * origin_bits p ≤ p := by
  have hp0 : p ≠ 0 := by omega
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    have hq := Nat.log_lt_of_lt_pow hp0 h
    omega
  · split
    · rename_i h
      have hq := Nat.log_lt_of_lt_pow hp0 h
      omega
    · rename_i h
      have hq := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_gt h)
      exact (wide_bits _ hq).trans (Nat.pow_log_le_self _ hp0)

/-- At all scales the base charge alone exceeds two. -/
theorem origin_three (p : ℕ) : 3 ≤ origin_bits p := by
  unfold origin_bits
  dsimp only
  split_ifs <;> omega

/-- The power ratio and the period together fit into the base charge. -/
theorem power_cap (H p : ℕ) (hp : 0 < p) (hg : 3^p < 2^H)
    (hsep : 1 / ((2 : ℝ) ^ 100 * (p : ℝ) ^ 75) < SyracuseCapacity.excess H p) :
    ∃ T : ℕ, 2 ^ H ≤ T * (2 ^ H - 3 ^ p) ∧ p * T < 2 ^ origin_bits p := by
  obtain ⟨h₁, h₂, h₃⟩ := SyracuseFactors.dyadic_gap H p hp hg hsep
  let q := Nat.log 2 p
  have hq : p < 2 ^ (q+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  unfold origin_bits
  dsimp only
  split
  · rename_i h
    refine ⟨2^24, h₁ h, ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^24)
    rw [← pow_add] at hh
    exact hh
  · split
    · rename_i h
      refine ⟨2^42, h₂ h, ?_⟩
      have hh := Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 2^42)
      rw [← pow_add] at hh
      exact hh
    · refine ⟨2^101 * p^75, h₃, ?_⟩
      calc
        p * (2^101 * p^75) = 2^101 * p^76 := by
          rw [show (76:ℕ) = 75+1 by rfl, pow_succ p 75]
          rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.mul_assoc, Nat.mul_comm p]
        _ < 2^101 * (2^(q+1))^76 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hq (by decide : (76:ℕ) ≠ 0)) (by positivity)
        _ = 2^(177+76*q) := by
          rw [← pow_mul, ← pow_add, show 101+(q+1)*76 = 177+76*q by omega]

end SyracuseLag

/-!
# A height bound from the discrepancy of a cyclic word

Scale each term in the affine constant by three. The upper prefix
discrepancy then controls every scaled term by the same power of two.
All exponent comparisons use only natural numbers.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- Raising to the period converts a bound on prefix sums into a bound on powers. -/
lemma prefix_powers {p H k s L : ℕ} (hp : 0 < p) (hg : 3^p < 2^H)
    (hk : k ≤ p) (hs : p*s ≤ k*H + p*L) :
    2^s * 3^(p-k) ≤ 2^(H+L) := by
  have hcancel : H * (p-k) + k * H = H*p := by
    rw [mul_comm k H, ← mul_add, Nat.sub_add_cancel hk]
  have he : s*p + H*(p-k) ≤ (H+L)*p := by
    rw [mul_comm s p, add_mul, mul_comm L p]
    omega
  have hpow : (2^s * 3^(p-k))^p ≤ (2^(H+L))^p := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (p-k) p, pow_mul 3]
    calc
      _ ≤ 2^(s*p) * (2^H)^(p-k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg.le _)
      _ = 2^(s*p + H*(p-k)) := by rw [pow_add, pow_mul 2 H]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  by_contra! h
  exact (Nat.pow_lt_pow_left h hp.ne').not_ge hpow

/-- Multiply by an arbitrary initial dyadic scale to run the induction on suffixes. -/
private lemma scaled_constant (u : List ℕ) (z B : ℕ)
    (h : ∀ k < u.length, z * 2^(u.take k).sum * 3^(u.length-k) ≤ B) :
    3*z*syracuseAffineConstant u ≤ u.length * B := by
  induction u generalizing z with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
    have hh := h 0 (by simp)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero,
      List.length_cons, pow_succ] at hh
    have htail := ih (z * 2^a) (by
      intro k hk
      have hk' := h (k+1) (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hk)
      simpa only [List.take_succ_cons, List.sum_cons, List.length_cons,
        Nat.add_sub_add_right, pow_add, mul_assoc] using hk')
    rw [syracuseAffineConstant, List.length_cons]
    calc
      _ = z*(3^u.length*3) + 3*(z*2^a)*syracuseAffineConstant u := by ring
      _ ≤ B + u.length*B := Nat.add_le_add hh htail
      _ = _ := by ring

/-- Every prefix controlled by the same discrepancy gives a uniform affine bound. -/
theorem affine_cap (u : List ℕ) (L : ℕ)
    (hg : 3^u.length < 2^u.sum)
    (h : ∀ k < u.length, u.length * (u.take k).sum ≤ k * u.sum + u.length * L) :
    3 * syracuseAffineConstant u ≤ u.length * 2^(u.sum + L) := by
  have hp : 0 < u.length := List.length_pos_iff.mpr (by
    intro he
    simp [he] at hg)
  have hb := scaled_constant u 1 (2^(u.sum+L)) (by
    intro k hk
    rw [one_mul]
    exact prefix_powers hp hg hk.le (h k hk))
  rwa [mul_one] at hb

end SyracuseFactors

/-!
# Scores for factors of a mechanical word

Prefix sums in a factor differ from the zero-phase prefix sums by binary
carries. Each carry is monotone in the phase, so their sum distinguishes
the carry vectors and hence the factors.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The lower mechanical word of slope `H / p`, indexed from zero. -/
def mechanicalLetter (p H i : ℕ) : ℕ := (i + 1) * H / p - i * H / p

/-- The extra unit in the prefix quotient at the given phase. -/
private def prefixCarry (p H phase s : ℕ) : ℕ := (phase + (s * H) % p) / p

/-- The number of prefixes of length at most `t` that carry at the start `i`. -/
def mechanicalScore (p H t i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range t, prefixCarry p H ((i * H) % p) (k + 1)

/-- At a phase strictly below the denominator a prefix can carry at most once. -/
private theorem prefixCarry_le_one {p H phase s : ℕ} (hp : 0 < p) (hr : phase < p) :
    prefixCarry p H phase s ≤ 1 := by
  unfold prefixCarry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  have hs := Nat.mod_lt (s * H) hp
  omega

/-- There are at most `t + 1` possible scores for length-`t` factors. -/
theorem mechanicalScore_le (p H t i : ℕ) (hp : 0 < p) : mechanicalScore p H t i ≤ t := by
  calc
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℕ) :=
      Finset.sum_le_sum (fun _ _ => prefixCarry_le_one hp (Nat.mod_lt _ hp))
    _ = _ := by simp

/-- The floor of a sum splits into the two floors and their carry. -/
private theorem prefix_quotient {p : ℕ} (hp : 0 < p) (H i s : ℕ) :
    (i + s) * H / p = i * H / p + s * H / p + prefixCarry p H ((i * H) % p) s := by
  have hsplit : (i + s) * H =
      (i * H % p + s * H % p) + p * (i * H / p + s * H / p) := by
    calc
      (i + s) * H = i * H + s * H := by ring
      _ = (i * H % p + p * (i * H / p)) + (s * H % p + p * (s * H / p)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div (i * H) p).symm (Nat.mod_add_div (s * H) p).symm
      _ = _ := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hp]
  unfold prefixCarry
  ac_rfl

/-- Equal sums of pointwise ordered carries imply equality at every coordinate. -/
private theorem prefixCarry_eq_of_order {p H t r u : ℕ} (hphase : r ≤ u)
    (hscore : (∑ k ∈ Finset.range t, prefixCarry p H r (k + 1)) =
      ∑ k ∈ Finset.range t, prefixCarry p H u (k + 1)) {k : ℕ} (hk : k < t) :
    prefixCarry p H r (k + 1) = prefixCarry p H u (k + 1) := by
  have hle (a : ℕ) : prefixCarry p H r (a + 1) ≤ prefixCarry p H u (a + 1) :=
    Nat.div_le_div_right (Nat.add_le_add_right hphase _)
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun a _ => hle a)
    ⟨k, Finset.mem_range.mpr hk, lt_of_le_of_ne (hle k) hne⟩
  exact (ne_of_lt hlt) hscore

/-- Equal scores identify every mechanical letter in the two factors. -/
theorem mechanicalLetter_eq_of_score {p H t i j : ℕ} (hp : 0 < p)
    (hscore : mechanicalScore p H t i = mechanicalScore p H t j) {k : ℕ} (hk : k < t) :
    mechanicalLetter p H (i + k) = mechanicalLetter p H (j + k) := by
  let r := (i * H) % p
  let u := (j * H) % p
  have heq (s : ℕ) (hs : s ≤ t) : prefixCarry p H r s = prefixCarry p H u s := by
    cases s with
    | zero =>
      have hr : r < p := Nat.mod_lt _ hp
      have hu : u < p := Nat.mod_lt _ hp
      simp only [prefixCarry, zero_mul, Nat.zero_mod, Nat.add_zero,
        Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hu]
    | succ s =>
      rcases le_total r u with hru | hur
      · exact prefixCarry_eq_of_order hru hscore (by omega)
      · exact (prefixCarry_eq_of_order hur hscore.symm (by omega)).symm
  have hkcarry := heq k hk.le
  have hscarry := heq (k + 1) (Nat.succ_le_of_lt hk)
  unfold mechanicalLetter
  rw [Nat.add_assoc, Nat.add_assoc, prefix_quotient hp H i (k + 1), prefix_quotient hp H i k,
    prefix_quotient hp H j (k + 1), prefix_quotient hp H j k]
  change i * H / p + (k + 1) * H / p + prefixCarry p H r (k + 1) -
      (i * H / p + k * H / p + prefixCarry p H r k) =
    j * H / p + (k + 1) * H / p + prefixCarry p H u (k + 1) -
      (j * H / p + k * H / p + prefixCarry p H u k)
  rw [hkcarry, hscarry]
  omega

end SyracuseFactors

/-!
# Prefix discrepancy of an edited mechanical word

The shortfall on the complementary arc is bounded by the number of edited
letters because the reference letters are at most two and the actual letters
are positive. Subtracting the complementary bound controls the prefix.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The number of positions different from the mechanical word of the same mean. -/
def edits (w : List ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i =>
    w.getD i 0 ≠ (i + 1) * w.sum / w.length - i * w.sum / w.length)).card

/-- A letter of the word, extended periodically over the natural cut indices. -/
private def cyclicLetter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0

/-- The sum of `k` consecutive actual letters starting at cut `i`. -/
private def arcSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, cyclicLetter w (i + j)

/-- Indexing every position gives the sum of a list. -/
private theorem list_sum_eq_index_sum (w : List ℕ) :
    w.sum = ∑ j ∈ Finset.range w.length, w.getD j 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- The periodic sum agrees with the corresponding prefix of the rotated word. -/
private theorem arcSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : arcSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [list_sum_eq_index_sum, hlen]
  unfold arcSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [cyclicLetter, List.getElem_rotate, Nat.add_comm j i,
    List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Reducing a mechanical index modulo its denominator leaves the letter unchanged. -/
private theorem mechanicalLetter_mod {p : ℕ} (hp : 0 < p) (H i : ℕ) :
    mechanicalLetter p H i = mechanicalLetter p H (i % p) := by
  let r := i % p
  let q := i / p
  have hsplit : i = r + p * q := (Nat.mod_add_div i p).symm
  have hquot (s : ℕ) : (s + p * q) * H / p = s * H / p + q * H := by
    rw [show (s + p * q) * H = s * H + p * (q * H) by ring, Nat.add_mul_div_left _ _ hp]
  unfold mechanicalLetter
  conv_lhs => rw [hsplit]
  rw [show r + p * q + 1 = (r + 1) + p * q by omega, hquot, hquot]
  change (r + 1) * H / p + q * H - (r * H / p + q * H) = (r + 1) * H / p - r * H / p
  omega

/-- A mechanical letter is at most two when the mean is less than two. -/
private theorem mechanicalLetter_le_two {p H : ℕ} (hp : 0 < p) (hmean : H < 2 * p) (i : ℕ) :
    mechanicalLetter p H i ≤ 2 := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i * H / p))
  have hbound : (i + 1) * H < (i * H / p + 3) * p := by
    calc
      _ = i * H + H := by ring
      _ < (i * H / p + 1) * p + 2 * p := Nat.add_lt_add hi hmean
      _ = _ := by ring
  have hdiv := (Nat.div_lt_iff_lt_mul hp).mpr hbound
  unfold mechanicalLetter
  omega

/-- Mechanical letters telescope to the increment of the cumulative quotient. -/
private theorem sum_mechanicalLetter (p H i k : ℕ) :
    (∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) = (i + k) * H / p - i * H / p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold mechanicalLetter
    rw [Nat.add_assoc]
    have h₁ : i * H / p ≤ (i + k) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    have h₂ : (i + k) * H / p ≤ (i + (k + 1)) * H / p := by
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_right H (by omega)
    omega

/-- A mechanical arc, increased by one, dominates its length times the mean. -/
private theorem mul_length_le_mechanical {p : ℕ} (hp : 0 < p) (H i k : ℕ) :
    k * H ≤ p * ((∑ j ∈ Finset.range k, mechanicalLetter p H (i + j)) + 1) := by
  rw [sum_mechanicalLetter]
  have h₁ : i * H / p + k * H / p ≤ (i + k) * H / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [add_mul, add_mul i k H]
    exact add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have h₂ : k * H < (k * H / p + 1) * p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (k * H / p))
  calc
    _ ≤ (k * H / p + 1) * p := h₂.le
    _ ≤ ((i + k) * H / p - i * H / p + 1) * p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

/-- The indicator that an original index is an edited position. -/
private def editIndicator (w : List ℕ) (r : ℕ) : ℕ :=
  if w.getD r 0 ≠ mechanicalLetter w.length w.sum r then 1 else 0

/-- A cyclic arc of length at most one lap encounters at most `edits w` edits. -/
private theorem sum_editIndicator_le {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) :
    (∑ j ∈ Finset.range k, editIndicator w ((i + j) % w.length)) ≤ edits w := by
  unfold editIndicator edits
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (i + j) % w.length)
  · intro j hj
    have hbad := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp), hbad⟩
  · intro a ha b hb he
    have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).trans_le hk
    have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).trans_le hk
    have hmod : Nat.ModEq w.length (a + i) (b + i) := by
      change (a + i) % w.length = (b + i) % w.length
      rwa [add_comm a i, add_comm b i]
    have hc := Nat.ModEq.add_right_cancel' i hmod
    change a % w.length = b % w.length at hc
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc

/-- An actual positive letter falls short of its reference by at most one edit. -/
private theorem mechanicalLetter_le_with_edit {w : List ℕ} (hp : 0 < w.length)
    (hpositive : ∀ a ∈ w, 0 < a) (hmean : w.sum < 2 * w.length) (i : ℕ) :
    mechanicalLetter w.length w.sum i ≤ cyclicLetter w i + editIndicator w (i % w.length) := by
  let r := i % w.length
  rw [mechanicalLetter_mod hp w.sum i]
  change mechanicalLetter w.length w.sum r ≤ w.getD r 0 + editIndicator w r
  have hr : r < w.length := Nat.mod_lt _ hp
  have ha : 0 < w.getD r 0 := hpositive _ (by
    rw [List.getD_eq_getElem w 0 hr]
    exact List.getElem_mem hr)
  unfold editIndicator
  by_cases he : w.getD r 0 = mechanicalLetter w.length w.sum r
  · rw [if_neg (not_not_intro he), add_zero, he]
  · rw [if_pos he]
    exact (mechanicalLetter_le_two hp hmean r).trans (by omega)

/-- The complementary arc controls the excess of an edited prefix over the mean. -/
theorem edit_prefix_bound (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hmean : w.sum < 2 * w.length) (i k : ℕ) (hk : k ≤ w.length) :
    w.length * ((w.rotate i).take k).sum ≤ k * w.sum + w.length * (edits w + 1) := by
  have hp : 0 < w.length := by omega
  let m := w.length - k
  have hm : m ≤ w.length := Nat.sub_le _ _
  have hlen : k + m = w.length := Nat.add_sub_of_le hk
  have hwhole : arcSum w i w.length = w.sum := by
    rw [arcSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
    exact (List.rotate_perm w i).sum_eq
  have harcs : arcSum w i k + arcSum w (i + k) m = w.sum := by
    rw [← hwhole, ← hlen]
    unfold arcSum
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hmech : (∑ j ∈ Finset.range m, mechanicalLetter w.length w.sum (i + k + j)) ≤
      arcSum w (i + k) m + edits w := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, (cyclicLetter w (i + k + j) +
          editIndicator w ((i + k + j) % w.length)) :=
        Finset.sum_le_sum (fun j _ => mechanicalLetter_le_with_edit hp hpositive hmean (i + k + j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add_left (sum_editIndicator_le hp (i + k) hm) _
  have hlower : m * w.sum ≤ w.length * (arcSum w (i + k) m + edits w + 1) :=
    (mul_length_le_mechanical hp w.sum (i + k) m).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmech))
  have hbound : w.length * arcSum w i k + w.length * arcSum w (i + k) m ≤
      (k * w.sum + w.length * (edits w + 1)) + w.length * arcSum w (i + k) m := by
    calc
      _ = w.length * w.sum := by rw [← mul_add, harcs]
      _ = k * w.sum + m * w.sum := by rw [← add_mul, hlen]
      _ ≤ k * w.sum + w.length * (arcSum w (i + k) m + edits w + 1) := Nat.add_le_add_left hlower _
      _ = _ := by ring
  rw [← arcSum_eq_take hp i hk]
  exact Nat.add_le_add_iff_right.mp hbound

end SyracuseFactors

/-!
# Balance and the mechanical rotation

A maximum of the centered prefix walk gives a rotation whose prefixes lie
below the mean. If equal-length factors differ by at most one, conservation
of their sums identifies these prefixes with the lower mechanical word.
-/

set_option autoImplicit false

namespace SyracuseFactors

/-- The sum of a window read in the periodic extension of the word. -/
private def windowSum (w : List ℕ) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, w.getD ((i + j) % w.length) 0

/-- The sum of a list agrees with the sum over its valid positions. -/
private theorem sum_indexed_letters (v : List ℕ) :
    v.sum = ∑ j ∈ Finset.range v.length, v.getD j 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.sum_cons, List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

/-- A window no longer than a period is the corresponding rotated prefix. -/
private theorem windowSum_eq_take {w : List ℕ} (hp : 0 < w.length) (i : ℕ) {k : ℕ}
    (hk : k ≤ w.length) : windowSum w i k = ((w.rotate i).take k).sum := by
  have hlen : ((w.rotate i).take k).length = k := by
    rw [List.length_take, List.length_rotate, min_eq_left hk]
  rw [sum_indexed_letters, hlen]
  unfold windowSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < ((w.rotate i).take k).length := by rw [hlen]; exact Finset.mem_range.mp hj
  rw [List.getD_eq_getElem _ 0 hj', List.getElem_take]
  simp only [List.getElem_rotate, Nat.add_comm j i, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)]

/-- Every full-period window has the original letter sum. -/
private theorem windowSum_full {w : List ℕ} (hp : 0 < w.length) (i : ℕ) :
    windowSum w i w.length = w.sum := by
  rw [windowSum_eq_take hp i le_rfl, ← List.length_rotate w i, List.take_length]
  exact (List.rotate_perm w i).sum_eq

/-- Each letter contributes once at each offset when all starting cuts are summed. -/
private theorem sum_window_starts {w : List ℕ} (hp : 0 < w.length) (k : ℕ) :
    (∑ i ∈ Finset.range w.length, windowSum w i k) = k * w.sum := by
  unfold windowSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ Finset.range k, w.sum := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [windowSum, Nat.add_comm j] using windowSum_full hp j
    _ = _ := by simp

/-- At a maximum of the centered prefix walk every following prefix lies below the mean. -/
private theorem exists_start_le_mean {w : List ℕ} (hp : 0 < w.length) :
    ∃ i < w.length, ∀ k ≤ w.length, windowSum w i k * w.length ≤ k * w.sum := by
  let center (i : ℕ) : ℤ := (w.length : ℤ) * (windowSum w 0 i : ℤ) - (i : ℤ) * w.sum
  have hsplit (i k : ℕ) : windowSum w 0 (i + k) = windowSum w 0 i + windowSum w i k := by
    simp only [windowSum, Nat.zero_add, Finset.sum_range_add]
  have hcenter (i k : ℕ) : center (i + k) =
      center i + (w.length : ℤ) * (windowSum w i k : ℤ) - (k : ℤ) * w.sum := by
    dsimp only [center]
    rw [hsplit]
    push_cast
    ring
  have hperiod (i : ℕ) : center (i + w.length) = center i := by
    rw [hcenter, windowSum_full hp]
    ring
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range w.length) center hne
  have hil := Finset.mem_range.mp hi
  refine ⟨i, hil, ?_⟩
  intro k hk
  have hend : center (i + k) ≤ center i := by
    by_cases hlt : i + k < w.length
    · exact hmax _ (Finset.mem_range.mpr hlt)
    · rw [show i + k = (i + k - w.length) + w.length by omega, hperiod]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hbound : (windowSum w i k : ℤ) * (w.length : ℤ) ≤ (k : ℤ) * w.sum := by
    linarith only [hcenter i k, hend]
  exact_mod_cast hbound

/-- A word whose prefixes are the lower mechanical quotients has no edited letters. -/
private theorem edits_eq_zero_of_prefix (v : List ℕ)
    (hprefix : ∀ k ≤ v.length, (v.take k).sum = k * v.sum / v.length) : edits v = 0 := by
  unfold edits
  rw [Finset.card_filter]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hstep := List.sum_take_succ v j hj'
  rw [hprefix (j + 1) (Nat.succ_le_of_lt hj'), hprefix j hj'.le] at hstep
  apply if_neg
  apply not_not_intro
  rw [List.getD_eq_getElem v 0 hj']
  omega

/-- If every rotation has many mechanical edits, some two equal-length factors differ by at least two. -/
theorem unbalanced_of_edits (w : List ℕ) (hp : 0 < w.length)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 * (edits (w.rotate d)) ^ 2) :
    ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum := by
  by_contra hbalanced
  obtain ⟨i, hi, hlow⟩ := exists_start_le_mean hp
  have hprefix (k : ℕ) (hk : k ≤ w.length) : windowSum w i k = k * w.sum / w.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [windowSum]
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [windowSum_full hp, Nat.mul_div_cancel_left _ hp]
    have hle : windowSum w i k ≤ k * w.sum / w.length :=
      (Nat.le_div_iff_mul_le hp).mpr (hlow k hk)
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hall (j : ℕ) (hj : j ∈ Finset.range w.length) : windowSum w j k ≤ k * w.sum / w.length := by
      by_contra! hbig
      have hgap : windowSum w i k + 2 ≤ windowSum w j k := by omega
      rw [windowSum_eq_take hp i hk, windowSum_eq_take hp j hk] at hgap
      exact hbalanced ⟨i, j, k, hi, Finset.mem_range.mp hj, hkpos, hklt, hgap⟩
    have hstrict := Finset.sum_lt_sum hall ⟨i, Finset.mem_range.mpr hi, hlt⟩
    rw [sum_window_starts hp, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    change k * w.sum < w.length * (k * w.sum / w.length) at hstrict
    rw [mul_comm w.length] at hstrict
    exact (not_lt_of_ge (Nat.div_mul_le_self _ _)) hstrict
  have hz : edits (w.rotate i) = 0 := by
    apply edits_eq_zero_of_prefix
    intro k hk
    rw [List.length_rotate] at hk
    rw [List.length_rotate, (List.rotate_perm w i).sum_eq, ← windowSum_eq_take hp i hk]
    exact hprefix k hk
  have h := hedits i
  rw [hz] at h
  omega

/-- At a maximum of the centered walk, every prefix of the rotation is below its mean. -/
theorem centered_prefix {w : List ℕ} (hp : 0 < w.length) :
    ∃ a < w.length, ∀ k ≤ w.length,
      w.length * ((w.rotate a).take k).sum ≤ k * w.sum := by
  obtain ⟨a, ha, h⟩ := exists_start_le_mean hp
  refine ⟨a, ha, fun k hk => ?_⟩
  rw [Nat.mul_comm, ← windowSum_eq_take hp a hk]
  exact h k hk

end SyracuseFactors

/-!
# A common origin for all rotation comparisons

At a maximizing cut for the centered prefix sums the affine constant is
small. Each translated cut pays at most the positive mass of the shift.
The estimate works with the numerator and the reduced denominator added.
-/

set_option autoImplicit false

namespace SyracuseLag

open SyracuseCapacity (excess)

/-- Select the positive sign in the uniform two-logarithm separation bound. -/
private lemma signed_separation {p H : ℕ} (hp : 0 < p) (hg : 3^p < 2^H) :
    1 / ((2:ℝ)^100 * (p:ℝ)^75) < excess H p := by
  have hH : 0 < H := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hg
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^p from Nat.succ_le_of_lt (by positivity))) hg
  have hpos : 0 < excess H p := by
    have hpow : (3:ℝ)^p < 2^H := by exact_mod_cast hg
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have h := CollatzPade.log_two_log_three_separation H p hH hp
  change 1 / ((2:ℝ)^100 * (p:ℝ)^75) < |excess H p| at h
  rwa [abs_of_pos hpos] at h

/-- Absorb the additive denominator using the strict estimate on the multiplier. -/
private lemma lifted_bound {g K X p H T M E : ℕ} (hg : 0 < g)
    (hD : g * K = 2^H - 3^p) (hX : 3 * (g * X) ≤ p * 2^(H+E))
    (hT : 2^H ≤ T * (2^H - 3^p)) (hM : p * T < 2^M) :
    X + K ≤ 2 ^ (Nat.clog 2 K + M + E) := by
  have h : X ≤ K * (p*T) * 2^E := by
    apply Nat.le_of_mul_le_mul_left _ hg
    calc
      g * X ≤ p * 2^(H+E) :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hX
      _ = p * (2^H * 2^E) := by rw [pow_add]
      _ ≤ p * (T * (2^H - 3^p) * 2^E) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ hT)
      _ = g * (K * (p*T) * 2^E) := by rw [← hD]; ac_rfl
  have hk : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide : 1 < 2) K
  calc
    X + K ≤ K * (p*T) * 2^E + K * 2^E :=
      Nat.add_le_add h (Nat.le_mul_of_pos_right _ (by positivity))
    _ = K * (p*T+1) * 2^E := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    _ ≤ (2 ^ Nat.clog 2 K * 2^M) * 2^E := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hM)
    _ = 2^(Nat.clog 2 K + M + E) := by rw [pow_add, pow_add]

/-- At one cut all the shifted numerators obey their positive-mass bounds. -/
theorem exists_origin (w : List ℕ) (hp : 0 < w.length) (hg : 3^w.length < 2^w.sum)
    (g K : ℕ) (X : ℕ → ℕ) (hg₀ : 0 < g) (hD : g * K = 2^w.sum - 3^w.length)
    (hX : ∀ i, g * X i = syracuseAffineConstant (w.rotate i)) :
    ∃ a : ℕ, X a + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length) ∧
      ∀ t : ℕ, X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
  obtain ⟨a, _, ha⟩ := SyracuseFactors.centered_prefix hp
  obtain ⟨T, hT, hM⟩ := power_cap w.sum w.length hp hg (signed_separation hp hg)
  have ht (t : ℕ) : X (a+t) + K ≤ 2 ^ (Nat.clog 2 K + origin_bits w.length + mass w t) := by
    apply lifted_bound hg₀ hD _ hT hM
    rw [hX]
    have hsum := (List.rotate_perm w (a+t)).sum_eq
    have hrot : 3^(w.rotate (a+t)).length < 2^(w.rotate (a+t)).sum := by
      rwa [List.length_rotate, hsum]
    have hcap := SyracuseFactors.affine_cap _ (mass w t) hrot (by
      intro k hk
      rw [List.length_rotate] at hk
      rw [List.length_rotate, hsum]
      have h := Nat.mul_le_mul_left w.length (shifted_prefix w a t k hk.le)
      rw [Nat.mul_add] at h
      exact h.trans (Nat.add_le_add_right (ha k hk.le) _))
    rwa [List.length_rotate, hsum] at hcap
  refine ⟨a, ?_, ht⟩
  simpa [mass] using ht 0

end SyracuseLag

/-!
# Block vocabularies near a low cut

The common low cut of the affine orbit gives a starting height bound
for each nearby sequence of disjoint blocks.
-/

set_option autoImplicit false

namespace SyracuseVocab

open SyracuseRotation SyracuseLag

/-- The low-origin charge is bounded by a constant times the binary length. -/
private theorem origin_bits_le_binary_length (p : ℕ) :
    origin_bits p ≤ 177*(Nat.log 2 p+1) := by
  unfold origin_bits
  dsimp
  split
  · omega
  · split <;> omega

/-- Every sufficiently long sequence of disjoint blocks near the low cut uses many words. -/
theorem word_count
    (hlocal : ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ g : ℕ, N ≤ g → IsEmpty (Run d h N g)) :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        ∃ a : ℕ, a < p ∧ ∀ g : ℕ, N ≤ g → N*g < p →
          Nat.clog 2 K + Nat.log 2 p + 1 ≤ h*g →
            ∀ t : ℕ, t ≤ g →
              d < ((Finset.range N).image fun j =>
                List.ofFn fun i : Fin g => w.getD ((a+t+j*g+i.val) % p) 0).card := by
  intro d h
  obtain ⟨N, hN, hempty⟩ := hlocal d (177*h+1)
  refine ⟨N, hN, ?_⟩
  intro w hpos hprim hgap p D K
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  have hp : 0 < p := List.length_pos_iff.mpr hw
  let G := Nat.gcd D (syracuseAffineConstant w)
  obtain ⟨X, hG, hK, hGK, hX, hper, hodd, hrow, hneq⟩ :=
    scaled_orbit w hpos hprim hgap
  obtain ⟨a, ha, _⟩ := exists_origin w hp hgap G K X hG hGK hX
  let C : Cycle := {
    p := p
    K := K
    B := Nat.clog 2 K+origin_bits p
    e := fun i => letter w (a+i)
    X := fun i => X (a+i)
    hp := hp
    hK := hK
    he := fun i => by
      rw [letter, List.getD_eq_getElem _ 0 (Nat.mod_lt _ hp)]
      exact hpos _ (List.getElem_mem _)
    hx := fun i => by have h := hodd (a+i); omega
    hodd := fun i => hodd (a+i)
    ep := fun i => by
      change letter w (a+(i+w.length)) = letter w (a+i)
      simp only [letter, ← Nat.add_assoc, Nat.add_mod_right]
    xp := fun i => by rw [← Nat.add_assoc, hper]
    hlow := by simpa only [Nat.add_zero] using ha
    row := fun i => by rw [← Nat.add_assoc, hrow]
    hneq := fun i t ht hl => by rw [← Nat.add_assoc]; exact hneq _ t ht hl
  }
  refine ⟨a % p, Nat.mod_lt _ hp, ?_⟩
  intro g hg hperiod hbudget t ht
  have hB : C.B ≤ 177*h*g := by
    have horigin := origin_bits_le_binary_length p
    change Nat.clog 2 K+origin_bits p ≤ 177*h*g
    calc
      _ ≤ 177*(Nat.clog 2 K+Nat.log 2 p+1) := by omega
      _ ≤ 177*(h*g) := Nat.mul_le_mul_left _ hbudget
      _ = _ := by rw [Nat.mul_assoc]
  have hstart : C.X t+C.K ≤ 2^((177*h+1)*g) := by
    calc
      _ ≤ 2^t*(C.X 0+C.K) := by simpa only [zero_add] using cycle_height C 0 t
      _ ≤ 2^t*2^C.B := Nat.mul_le_mul_left _ C.hlow
      _ = 2^(t+C.B) := (pow_add (2 : ℕ) t C.B).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.add_mul, one_mul]
        omega
  have hc := cycle_block_count C d (177*h+1) N g t hN (hN.trans_le hg)
    hperiod hstart (hempty g hg)
  simpa only [cycleBlock, C, letter, Nat.add_assoc, Nat.mod_add_mod] using hc

end SyracuseVocab

/-!
# Reading affine diversity on consecutive disjoint blocks of a word
-/

set_option autoImplicit false

namespace SyracuseVocab

/-- An open run would have at most as many distinct maps as labels. -/
theorem diversity_on_words (ha :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ g : ℕ, N ≤ g → ∀ x u M : ℕ → ℕ,
        (∀ i, i ≤ N → 0 < x i) →
        (∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)) →
        (∀ i, i < N → 0 < M i) →
        (∀ i, i < N → 2 ^ u i * x (i+1) = 3 ^ g * x i + M i) →
        (∀ i j, i < j → j ≤ N → x i ≠ x j) →
          d < ((Finset.range N).image fun i => (u i,M i)).card) :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        ∃ a : ℕ, a < p ∧ ∀ g : ℕ, N ≤ g → N*g < p →
          Nat.clog 2 K + Nat.log 2 p + 1 ≤ h*g →
            ∀ t : ℕ, t ≤ g →
              d < ((Finset.range N).image fun j =>
                List.ofFn fun i : Fin g => w.getD ((a+t+j*g+i.val) % p) 0).card := by
  apply word_count
  intro d h
  obtain ⟨N,hN,hn⟩ := ha d h
  refine ⟨N,hN,fun g hg => ⟨fun R => ?_⟩⟩
  have hc := hn g hg R.x (fun i => R.u (R.w i)) (fun i => R.M (R.w i))
    R.hx R.bound (fun i _ => R.pos (R.w i)) R.step
    (fun i j hij hj => R.distinct i j (hij.le.trans hj) hj hij.ne)
  let f (a : Fin d) := (R.u a,R.M a)
  have he : ((Finset.range N).image fun i => (R.u (R.w i),R.M (R.w i))) ⊆
      Finset.univ.image f := by
    intro _ hmem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_image.mpr ⟨R.w i,Finset.mem_univ _,rfl⟩
  have hd : (Finset.univ.image f).card ≤ d := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_image_le
      (s := (Finset.univ : Finset (Fin d))) (f := f)
  exact hc.not_ge ((Finset.card_le_card he).trans hd)

end SyracuseVocab

theorem solution :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        ∃ a : ℕ, a < p ∧ ∀ g : ℕ, N ≤ g → N*g < p →
          Nat.clog 2 K + Nat.log 2 p + 1 ≤ h*g →
            ∀ t : ℕ, t ≤ g →
              d < ((Finset.range N).image fun j =>
                List.ofFn fun i : Fin g => w.getD ((a+t+j*g+i.val) % p) 0).card :=
  SyracuseVocab.diversity_on_words syracuse_affine_block_diversity
