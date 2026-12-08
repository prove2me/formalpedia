-- Prove2me | solution 1 for PottsCIZeroFree.Supplement.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T10:40:41.735949+00:00
-- url     : https://prove2.me/submissions/ec11b5c4-e579-43bd-8f61-c66e916ac25e

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly
import Definitions.hex_b6.hex_f5.Def_PottsCIZeroFree_Supplement_holantPoly

/-!
# Theorem 5.6 (log-concave Holant polytube)

The first part of this file is a verbatim transplant of the complete Lean formalization of
the paper (namespaces `ZeroFreeness.*`), modules in topological order, each wrapped in its own
`section`.  The bridge to the platform definitions and the final `solution` follow at the end.
-/


/-! ===== transplanted module ZeroFreeness.Holant.Signatures ===== -/
section
set_option autoImplicit true


/-!
# Finite log-concave Holant signatures

Signatures are extended by zero beyond their finite arity.  The hypotheses
are precisely nonnegativity, interval positive support, adjacent
log-concavity, and a positive zeroth entry.  Initial support, all shift
comparisons, residual closure, and finiteness are conclusions.
-/

namespace ZeroFreeness.Holant

/-- A finite symmetric Boolean signature, with a positive empty input. -/
structure Signature where
  arity : ℕ
  value : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ value k
  outside : ∀ k, arity < k → value k = 0
  zero_pos : 0 < value 0
  support_interval : ∀ {i j k}, i ≤ j → j ≤ k →
    0 < value i → 0 < value k → 0 < value j
  log_concave : ∀ k, k + 2 ≤ arity →
    value k * value (k + 2) ≤ value (k + 1) ^ 2

namespace Signature

@[ext] theorem ext {f g : Signature} (ha : f.arity = g.arity)
    (hv : f.value = g.value) : f = g := by
  cases f
  cases g
  cases ha
  cases hv
  rfl

/-- Positive support is an initial interval; this follows from interval
support and positivity at zero. -/
theorem initial_support (f : Signature) {i k : ℕ} (hik : i ≤ k)
    (hk : 0 < f.value k) : 0 < f.value i :=
  f.support_interval (Nat.zero_le i) hik f.zero_pos hk

theorem positive_le_arity (f : Signature) {k : ℕ} (hk : 0 < f.value k) :
    k ≤ f.arity := by
  by_contra h
  rw [f.outside k (by omega)] at hk
  exact (lt_irrefl 0) hk

theorem zero_of_zero_le (f : Signature) {i k : ℕ} (hi : f.value i = 0)
    (hik : i ≤ k) : f.value k = 0 := by
  by_contra hk
  have hkpos := lt_of_le_of_ne (f.nonneg k) (Ne.symm hk)
  have hipos := f.initial_support hik hkpos
  simp [hi] at hipos

/-- Successive ratios decrease throughout the positive support. -/
theorem ratio_antitone (f : Signature) {a b : ℕ} (hab : a ≤ b)
    (hb : 0 < f.value (b + 1)) :
    f.value (b + 1) / f.value b ≤ f.value (a + 1) / f.value a := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      rcases eq_or_lt_of_le hab with hab | hab
      · subst a
        exact le_rfl
      have ha : a ≤ b := by omega
      have hb1 : 0 < f.value (b + 1) :=
        f.initial_support (by omega) hb
      have hb0 : 0 < f.value b := f.initial_support (by omega) hb
      have harity : b + 2 ≤ f.arity := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using f.positive_le_arity hb
      have hlc := f.log_concave b harity
      have hstep : f.value (b + 1 + 1) / f.value (b + 1) ≤
          f.value (b + 1) / f.value b := by
        apply (div_le_div_iff₀ hb1 hb0).2
        nlinarith [hlc]
      exact hstep.trans (ih ha hb1)

/-- The division-free ratio comparison, including all zero tails. -/
theorem ratio_cross_le (f : Signature) {k l : ℕ} (hkl : k ≤ l) :
    f.value k * f.value (l + 1) ≤ f.value (k + 1) * f.value l := by
  by_cases hz : f.value (l + 1) = 0
  · simp only [hz, mul_zero]
    exact mul_nonneg (f.nonneg _) (f.nonneg _)
  have hp : 0 < f.value (l + 1) :=
    lt_of_le_of_ne (f.nonneg _) (Ne.symm hz)
  have hk : 0 < f.value k := f.initial_support (by omega) hp
  have hl : 0 < f.value l := f.initial_support (by omega) hp
  have h := (div_le_div_iff₀ hl hk).1 (f.ratio_antitone hkl hp)
  simpa [mul_comm] using h

/-- The multiplicative form of shift monotonicity, before normalization. -/
theorem shift_product_le (f : Signature) (t k : ℕ) :
    f.value (t + k) * f.value 0 ≤ f.value t * f.value k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hzero : f.value (t + (k + 1)) = 0
      · simp only [hzero, zero_mul]
        exact mul_nonneg (f.nonneg t) (f.nonneg (k + 1))
      have hpos : 0 < f.value (t + (k + 1)) :=
        lt_of_le_of_ne (f.nonneg _) (Ne.symm hzero)
      have hk : 0 < f.value k := f.initial_support (by omega) hpos
      have htk : 0 < f.value (t + k) := f.initial_support (by omega) hpos
      have hratio := f.ratio_antitone (a := k) (b := t + k) (by omega)
        (show 0 < f.value (t + k + 1) by simpa [Nat.add_assoc] using hpos)
      have hcross : f.value (t + (k + 1)) * f.value k ≤
          f.value (k + 1) * f.value (t + k) := by
        simpa [Nat.add_assoc] using (div_le_div_iff₀ htk hk).1 hratio
      have hscale₁ := mul_le_mul_of_nonneg_right hcross (le_of_lt f.zero_pos)
      have hscale₂ := mul_le_mul_of_nonneg_left ih (f.nonneg (k + 1))
      apply (mul_le_mul_iff_left₀ hk).1
      calc
        (f.value (t + Nat.succ k) * f.value 0) * f.value k =
            (f.value (t + (k + 1)) * f.value k) * f.value 0 := by
              simp only [Nat.succ_eq_add_one]
              ring
        _ ≤ (f.value (k + 1) * f.value (t + k)) * f.value 0 := hscale₁
        _ = f.value (k + 1) * (f.value (t + k) * f.value 0) := by ring
        _ ≤ f.value (k + 1) * (f.value t * f.value k) := hscale₂
        _ = (f.value t * f.value (Nat.succ k)) * f.value k := by
          simp only [Nat.succ_eq_add_one]
          ring

/-- Equation (holant-shift-monotonicity), including the zero-support cases. -/
theorem shift_monotonicity (f : Signature) (hnorm : f.value 0 = 1)
    {t k : ℕ} (ht : 0 < f.value t) :
    f.value (t + k) / f.value t ≤ f.value k := by
  apply (div_le_iff₀ ht).2
  have h := f.shift_product_le t k
  rw [hnorm, mul_one] at h
  simpa [mul_comm] using h

theorem first_shift_le (f : Signature) (hnorm : f.value 0 = 1)
    (hfirst : 0 < f.value 1) (k : ℕ) :
    f.value (k + 1) / f.value 1 ≤ f.value k := by
  simpa [Nat.add_comm] using f.shift_monotonicity hnorm (k := k) hfirst

/-- Every normalized signature has at most geometric growth, uniformly
including entries outside its positive support. -/
theorem value_growth_bound (f : Signature) (hnorm : f.value 0 = 1) (k : ℕ) :
    f.value k ≤ (max 1 (f.value 1)) ^ k := by
  induction k with
  | zero => simp [hnorm]
  | succ k ih =>
    have hs := f.shift_product_le 1 k
    rw [hnorm, mul_one] at hs
    calc
      f.value (k + 1) ≤ f.value 1 * f.value k := by simpa [Nat.add_comm] using hs
      _ ≤ max 1 (f.value 1) * (max 1 (f.value 1)) ^ k :=
        mul_le_mul (le_max_right _ _) ih (f.nonneg k)
          ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
      _ = (max 1 (f.value 1)) ^ (k + 1) := by rw [pow_succ']

/-- The normalized residual after fixing `j` selected inputs and leaving
`r` free inputs. The entries beyond `r` are extended by zero. -/
noncomputable def normalizedResidual (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) : Signature where
  arity := r
  value k := if k ≤ r then f.value (j + k) / f.value j else 0
  nonneg k := by
    split
    · exact div_nonneg (f.nonneg _) (le_of_lt hj)
    · exact le_rfl
  outside k hk := by simp [show ¬ k ≤ r by omega]
  zero_pos := by simp [ne_of_gt hj]
  support_interval := by
    intro a b c hab hbc ha hc
    have hcr : c ≤ r := by
      by_contra h
      simp [h] at hc
    have hbr : b ≤ r := by omega
    have har : a ≤ r := by omega
    simp only [if_pos har] at ha
    simp only [if_pos hcr] at hc
    simp only [if_pos hbr]
    apply div_pos
    · apply f.support_interval (i := j + a) (k := j + c) (by omega) (by omega)
      · exact (div_pos_iff_of_pos_right hj).1 ha
      · exact (div_pos_iff_of_pos_right hj).1 hc
    · exact hj
  log_concave k hk := by
    have hk0 : k ≤ r := by omega
    have hk1 : k + 1 ≤ r := by omega
    simp only [if_pos hk0, if_pos hk1, if_pos hk]
    have hlc := f.log_concave (j + k) (by omega)
    have hscale := div_le_div_of_nonneg_right hlc (sq_nonneg (f.value j))
    simpa [div_pow, div_mul_div_comm, Nat.add_assoc, pow_two] using hscale

@[simp] theorem normalizedResidual_arity (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) :
    (f.normalizedResidual j r hjr hj).arity = r := rfl

@[simp] theorem normalizedResidual_value (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) (k : ℕ) :
    (f.normalizedResidual j r hjr hj).value k =
      if k ≤ r then f.value (j + k) / f.value j else 0 := rfl

@[simp] theorem normalizedResidual_zero (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) :
    (f.normalizedResidual j r hjr hj).value 0 = 1 := by
  simp [ne_of_gt hj]

/-- A positive residual entry is exactly a positive entry of its source. -/
theorem normalizedResidual_pos_iff (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) {k : ℕ} (hk : k ≤ r) :
    0 < (f.normalizedResidual j r hjr hj).value k ↔ 0 < f.value (j + k) := by
  simp only [normalizedResidual_value, if_pos hk]
  exact div_pos_iff_of_pos_right hj

/-- Residuals of residuals are residuals of the original signature.  This
is an exact equality of signatures, including the normalization factors. -/
theorem normalizedResidual_comp (f : Signature) (j r : ℕ)
    (hjr : j + r ≤ f.arity) (hj : 0 < f.value j) (t s : ℕ)
    (hts : t + s ≤ r) (ht : 0 < (f.normalizedResidual j r hjr hj).value t) :
    (f.normalizedResidual j r hjr hj).normalizedResidual t s hts ht =
      f.normalizedResidual (j + t) s (by omega)
        ((f.normalizedResidual_pos_iff j r hjr hj (by omega)).1 ht) := by
  apply Signature.ext
  · rfl
  funext k
  change (if k ≤ s then
      (if t + k ≤ r then f.value (j + (t + k)) / f.value j else 0) /
        (if t ≤ r then f.value (j + t) / f.value j else 0) else 0) =
    (if k ≤ s then f.value ((j + t) + k) / f.value (j + t) else 0)
  by_cases hk : k ≤ s
  · have htkr : t + k ≤ r := by omega
    have htr : t ≤ r := by omega
    simp only [if_pos hk, if_pos htkr, if_pos htr]
    rw [div_div_div_cancel_right₀ (ne_of_gt hj)]
    rw [Nat.add_assoc]
  · simp only [if_neg hk]

/-- Bounded indices describing all admissible residuals of one signature. -/
structure ResidualData (f : Signature) where
  shift : Fin (f.arity + 1)
  remaining : Fin (f.arity + 1)
  bound : shift.val + remaining.val ≤ f.arity
  positive : 0 < f.value shift.val

@[ext] theorem ResidualData.ext {f : Signature} {d e : ResidualData f}
    (hs : d.shift = e.shift) (hr : d.remaining = e.remaining) : d = e := by
  cases d
  cases e
  cases hs
  cases hr
  rfl

instance (f : Signature) : Finite (ResidualData f) :=
  Finite.of_injective (fun d : ResidualData f => (d.shift, d.remaining))
    (fun _ _ h => ResidualData.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable instance (f : Signature) : Fintype (ResidualData f) := Fintype.ofFinite _

noncomputable def ResidualData.signature {f : Signature} (d : ResidualData f) :
    Signature := f.normalizedResidual d.shift d.remaining d.bound d.positive

/-- Being one of the normalized residuals used in the paper. -/
def IsResidual (f g : Signature) : Prop :=
  ∃ j r, ∃ (hjr : j + r ≤ f.arity) (hj : 0 < f.value j),
    g = f.normalizedResidual j r hjr hj

/-- The actual finite list of residual signatures, with duplicate values removed. -/
noncomputable def allResiduals (f : Signature) : Finset Signature := by
  classical
  exact Finset.univ.image (fun d : ResidualData f => d.signature)

@[simp] theorem mem_allResiduals (f g : Signature) :
    g ∈ f.allResiduals ↔ f.IsResidual g := by
  classical
  simp only [allResiduals, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.shift, d.remaining, d.bound, d.positive, rfl⟩
  · rintro ⟨j, r, hjr, hj, rfl⟩
    refine ⟨⟨⟨j, by omega⟩, ⟨r, by omega⟩, hjr, hj⟩, rfl⟩

/-- Closure is transitive, including arbitrary mixtures of zero and one
pinnings at the incident edges. -/
theorem IsResidual.trans {f g h : Signature} (hfg : f.IsResidual g)
    (hgh : g.IsResidual h) : f.IsResidual h := by
  rcases hfg with ⟨j, r, hjr, hj, rfl⟩
  rcases hgh with ⟨t, s, hts, ht, rfl⟩
  refine ⟨j + t, s, by simpa only [normalizedResidual_arity] using
    (show j + t + s ≤ f.arity by
      simp only [normalizedResidual_arity] at hts
      omega),
    (f.normalizedResidual_pos_iff j r hjr hj (by
      simp only [normalizedResidual_arity] at hts
      omega)).1 ht, ?_⟩
  exact f.normalizedResidual_comp j r hjr hj t s hts ht

theorem IsResidual.zero {f g : Signature} (hfg : f.IsResidual g) : g.value 0 = 1 := by
  rcases hfg with ⟨j, r, hjr, hj, rfl⟩
  exact f.normalizedResidual_zero j r hjr hj

/-- A zero-child restriction is a residual, with no positivity test beyond
its unchanged zeroth entry. -/
theorem zero_child_isResidual (g : Signature) (r : ℕ) (hr : r ≤ g.arity) :
    g.IsResidual (g.normalizedResidual 0 r (by omega) g.zero_pos) :=
  ⟨0, r, by omega, g.zero_pos, rfl⟩

/-- A normalized one-child shift is a residual whenever its first entry
is positive. Its definition does not use any edge activity. -/
theorem one_child_isResidual (g : Signature) (r : ℕ) (hr : r + 1 ≤ g.arity)
    (hfirst : 0 < g.value 1) :
    g.IsResidual (g.normalizedResidual 1 r (by omega) hfirst) :=
  ⟨1, r, by omega, hfirst, rfl⟩

end Signature
/-- The finite residual family generated by the input family. -/
noncomputable def residualFamily (F : Finset Signature) : Finset Signature := by
  classical
  exact F.biUnion Signature.allResiduals

@[simp] theorem mem_residualFamily (F : Finset Signature) (g : Signature) :
    g ∈ residualFamily F ↔ ∃ f ∈ F, f.IsResidual g := by
  classical
  simp [residualFamily]

/-- In particular, the residual family is finite as a set of signatures. -/
theorem residualFamily_finite (F : Finset Signature) :
    {g | ∃ f ∈ F, f.IsResidual g}.Finite := by
  convert (residualFamily F).finite_toSet using 1
  ext g
  simp

theorem residualFamily_zero (F : Finset Signature) {g : Signature}
    (hg : g ∈ residualFamily F) : g.value 0 = 1 := by
  obtain ⟨f, _, hfg⟩ := (mem_residualFamily F g).1 hg
  exact hfg.zero

/-- Every further admissible child stays in the same finite family. -/
theorem residualFamily_closed (F : Finset Signature) {g h : Signature}
    (hg : g ∈ residualFamily F) (hgh : g.IsResidual h) : h ∈ residualFamily F := by
  obtain ⟨f, hf, hfg⟩ := (mem_residualFamily F g).1 hg
  exact (mem_residualFamily F h).2 ⟨f, hf, hfg.trans hgh⟩

/-- One finite constant controls the growth of every residual signature.
The inserted value one also covers the empty input family. -/
noncomputable def residualGrowthBound (F : Finset Signature) : ℝ := by
  classical
  exact (insert 1 ((residualFamily F).image fun g => g.value 1)).max'
    (Finset.insert_nonempty _ _)

theorem residualGrowthBound_one_le (F : Finset Signature) :
    1 ≤ residualGrowthBound F := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem residualGrowthBound_nonneg (F : Finset Signature) :
    0 ≤ residualGrowthBound F := (by norm_num : (0 : ℝ) ≤ 1).trans
      (residualGrowthBound_one_le F)

theorem residual_first_le_growthBound (F : Finset Signature) {g : Signature}
    (hg : g ∈ residualFamily F) : g.value 1 ≤ residualGrowthBound F := by
  classical
  exact Finset.le_max' (insert 1 ((residualFamily F).image fun h => h.value 1))
    (g.value 1) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, hg, rfl⟩))

/-- A uniform coefficient-growth estimate for the whole residual family. -/
theorem residual_value_le_pow_growthBound (F : Finset Signature) {g : Signature}
    (hg : g ∈ residualFamily F) (k : ℕ) :
    g.value k ≤ (residualGrowthBound F) ^ k := by
  have h := g.value_growth_bound (residualFamily_zero F hg) k
  exact h.trans (pow_le_pow_left₀
    ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
    (max_le (residualGrowthBound_one_le F) (residual_first_le_growthBound F hg)) k)

end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Signatures


/-! ===== transplanted module ZeroFreeness.Holant.Model ===== -/
section
set_option autoImplicit true


/-!
# Finite-subset semantics for Boolean Holant partition functions

The ambient edge type stays fixed when edges are deleted.  This permits exact
child identities without identifying different subtype state spaces.  A simple
graph is instantiated below by its actual unordered edge finset and incidence.
No recursion is assumed: the deletion identity is proved by splitting a powerset.
-/

namespace ZeroFreeness.Holant

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E R : Type*} [Fintype V] [DecidableEq E]

/-- The number of selected edges incident to a vertex. -/
def selectedDegree (inc : E → V → Prop) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => inc e v).card

@[simp] theorem selectedDegree_empty (inc : E → V → Prop) (v : V) :
    selectedDegree inc ∅ v = 0 := by simp [selectedDegree]

theorem selectedDegree_mono (inc : E → V → Prop) {S T : Finset E}
    (hST : S ⊆ T) (v : V) : selectedDegree inc S v ≤ selectedDegree inc T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

theorem selectedDegree_insert (inc : E → V → Prop) (e : E) (S : Finset E)
    (he : e ∉ S) (v : V) :
    selectedDegree inc (insert e S) v =
      selectedDegree inc S v + if inc e v then 1 else 0 := by
  by_cases h : inc e v
  · simp [selectedDegree, Finset.filter_insert, h, he]
  · simp [selectedDegree, Finset.filter_insert, h]

section Semiring
variable [CommSemiring R]

/-- The signature coefficient of a selected edge set. -/
def signatureWeight (inc : E → V → Prop) (f : V → ℕ → R) (S : Finset E) : R :=
  ∏ v, f v (selectedDegree inc S v)

/-- A single multivariate Holant monomial. -/
def weight (inc : E → V → Prop) (f : V → ℕ → R) (z : E → R) (S : Finset E) : R :=
  signatureWeight inc f S * ∏ e ∈ S, z e

/-- The actual finite subset partition sum. -/
def partition (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) : R :=
  ∑ S ∈ edges.powerset, weight inc f z S

@[simp] theorem weight_empty (inc : E → V → Prop) (f : V → ℕ → R) (z : E → R) :
    weight inc f z ∅ = ∏ v, f v 0 := by simp [weight, signatureWeight]

@[simp] theorem partition_empty (inc : E → V → Prop) (f : V → ℕ → R) (z : E → R) :
    partition inc ∅ f z = ∏ v, f v 0 := by simp [partition]

/-- Fixing an edge to one shifts precisely the signatures incident to it. -/
def shiftedSignature (inc : E → V → Prop) (f : V → ℕ → R) (e : E) : V → ℕ → R :=
  fun v k => f v (k + if inc e v then 1 else 0)

theorem weight_insert (inc : E → V → Prop) (f : V → ℕ → R)
    (z : E → R) (e : E) (S : Finset E) (he : e ∉ S) :
    weight inc f z (insert e S) = z e * weight inc (shiftedSignature inc f e) z S := by
  simp only [weight, signatureWeight, selectedDegree_insert inc e S he,
    shiftedSignature, Finset.prod_insert he]
  ring

/-- Exact deletion recursion for the unnormalized children, valid also when
an activity or the entire one-child vanishes. -/
theorem partition_deletion (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) (e : E) (he : e ∈ edges) :
    partition inc edges f z = partition inc (edges.erase e) f z +
      z e * partition inc (edges.erase e) (shiftedSignature inc f e) z := by
  conv_lhs => rw [← Finset.insert_erase he]
  rw [partition, Finset.sum_powerset_insert (Finset.notMem_erase e edges)]
  unfold partition
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  exact weight_insert inc f z e S (fun h =>
    (Finset.notMem_erase e edges) ((Finset.mem_powerset.mp hS) h))

/-- Vertexwise multiplication by constants multiplies the partition function
by their product, independently of all activities. -/
theorem partition_scale (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (c : V → R) (z : E → R) :
    partition inc edges (fun v k => c v * f v k) z =
      (∏ v, c v) * partition inc edges f z := by
  unfold partition weight signatureWeight
  simp only [Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- Values outside the actual vertex degree never affect the polynomial. -/
theorem partition_congr_signatures (inc : E → V → Prop) (edges : Finset E)
    (f g : V → ℕ → R) (z : E → R)
    (hfg : ∀ v k, k ≤ selectedDegree inc edges v → f v k = g v k) :
    partition inc edges f z = partition inc edges g z := by
  apply Finset.sum_congr rfl
  intro S hS
  unfold weight signatureWeight
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact hfg v _ (selectedDegree_mono inc (Finset.mem_powerset.mp hS) v)

/-- If a shifted signature is identically zero, so is the one-child. -/
theorem shifted_partition_zero (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) (e : E)
    (hdead : ∃ v, inc e v ∧ ∀ k, f v (k + 1) = 0) :
    partition inc edges (shiftedSignature inc f e) z = 0 := by
  obtain ⟨v, hv, hf⟩ := hdead
  apply Finset.sum_eq_zero
  intro S _
  unfold weight signatureWeight
  have hp : (∏ w, shiftedSignature inc f e w (selectedDegree inc S w)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simpa [shiftedSignature, hv] using hf (selectedDegree inc S v)
  rw [hp, zero_mul]

end Semiring

section Field
variable [Field R]

/-- Normalizing a signature at zero is multiplication by an activity-independent
scalar, including when some activities vanish. -/
def normalizedSignature (f : V → ℕ → R) : V → ℕ → R := fun v k => f v k / f v 0

theorem partition_normalization (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) (h0 : ∀ v, f v 0 ≠ 0) :
    partition inc edges f z = (∏ v, f v 0) *
      partition inc edges (normalizedSignature f) z := by
  rw [← partition_scale]
  congr 1
  funext v k
  exact (mul_div_cancel₀ (f v k) (h0 v)).symm

/-- Each shifted endpoint is divided by its first signature value. -/
def normalizedChildSignature (inc : E → V → Prop) (f : V → ℕ → R)
    (e : E) : V → ℕ → R :=
  fun v k => if inc e v then f v (k + 1) / f v 1 else f v k

def childCoefficient (inc : E → V → Prop) (f : V → ℕ → R) (e : E) : R :=
  ∏ v, if inc e v then f v 1 else 1

theorem partition_shift_normalization (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) (e : E)
    (h1 : ∀ v, inc e v → f v 1 ≠ 0) :
    partition inc edges (shiftedSignature inc f e) z =
      childCoefficient inc f e * partition inc edges (normalizedChildSignature inc f e) z := by
  rw [childCoefficient, ← partition_scale]
  congr 1
  funext v k
  by_cases h : inc e v
  · simp only [shiftedSignature, normalizedChildSignature, if_pos h]
    exact (mul_div_cancel₀ (f v (k + 1)) (h1 v h)).symm
  · simp [shiftedSignature, normalizedChildSignature, h]

/-- The normalized zero-child and one-child have exactly the paper's recursion.
In particular the normalized one-child is defined even when `z e = 0`. -/
theorem partition_normalized_deletion (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → R) (z : E → R) (e : E) (he : e ∈ edges)
    (h1 : ∀ v, inc e v → f v 1 ≠ 0) :
    partition inc edges f z = partition inc (edges.erase e) f z +
      z e * childCoefficient inc f e *
        partition inc (edges.erase e) (normalizedChildSignature inc f e) z := by
  rw [partition_deletion inc edges f z e he,
    partition_shift_normalization inc (edges.erase e) f z e h1, mul_assoc]

end Field

section Real

variable (inc : E → V → Prop) (edges : Finset E) (f : V → ℕ → ℝ) (x : E → ℝ)

lemma weight_nonneg (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ e ∈ edges, 0 ≤ x e) {S : Finset E} (hS : S ⊆ edges) :
    0 ≤ weight inc f x S :=
  mul_nonneg (Finset.prod_nonneg fun v _ => hf v _)
    (Finset.prod_nonneg fun e he => hx e (hS he))

/-- The empty configuration alone gives a strictly positive lower bound on
the entire nonnegative orthant. -/
theorem partition_ge_empty (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ e ∈ edges, 0 ≤ x e) : (∏ v, f v 0) ≤ partition inc edges f x := by
  simpa only [weight_empty, partition] using Finset.single_le_sum
    (s := edges.powerset) (f := weight inc f x)
    (fun S hS => weight_nonneg inc edges f x hf hx (Finset.mem_powerset.mp hS))
    (Finset.empty_mem_powerset edges)

theorem partition_pos (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hx : ∀ e ∈ edges, 0 ≤ x e) : 0 < partition inc edges f x :=
  lt_of_lt_of_le (Finset.prod_pos fun v _ => hf0 v) (partition_ge_empty inc edges f x hf hx)

theorem normalized_partition_ge_one (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, f v 0 = 1) (hx : ∀ e ∈ edges, 0 ≤ x e) :
    1 ≤ partition inc edges f x := by
  simpa only [hf0, Finset.prod_const_one] using partition_ge_empty inc edges f x hf hx

/-- Termwise monotonicity uses only the degrees that can actually occur. -/
theorem partition_mono_signatures (g : V → ℕ → ℝ)
    (hf : ∀ v k, 0 ≤ f v k) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (hfg : ∀ v k, k ≤ selectedDegree inc edges v → f v k ≤ g v k) :
    partition inc edges f x ≤ partition inc edges g x := by
  apply Finset.sum_le_sum
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  apply mul_le_mul_of_nonneg_right
  · exact Finset.prod_le_prod (fun v _ => hf v _) fun v _ =>
      hfg v _ (selectedDegree_mono inc hs v)
  · exact Finset.prod_nonneg fun e he => hx e (hs he)

/-- The log-concave shift inequality implies normalized child monotonicity by
comparing the actual finite subset summands. -/
theorem child_partition_le (e : E) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges.erase e, 0 ≤ x a)
    (hshift : ∀ v k, inc e v → k ≤ selectedDegree inc (edges.erase e) v →
      f v (k + 1) / f v 1 ≤ f v k) :
    partition inc (edges.erase e) (normalizedChildSignature inc f e) x ≤
      partition inc (edges.erase e) f x := by
  apply partition_mono_signatures inc (edges.erase e) _ x f
  · intro v k
    unfold normalizedChildSignature
    split_ifs
    · exact div_nonneg (hf v _) (hf v _)
    · exact hf v k
  · exact hx
  · intro v k hk
    unfold normalizedChildSignature
    split_ifs with h
    · exact hshift v k h hk
    · exact le_rfl

end Real

/-- Structural feasibility ignores activities, as required at zero base
coordinates in the separator expansion. -/
def Feasible (inc : E → V → Prop) (f : V → ℕ → ℝ) (S : Finset E) : Prop :=
  ∀ v, 0 < f v (selectedDegree inc S v)

/-- Initial-interval signature support gives downward closure of structural
feasibility, independently of zero activities. -/
theorem feasible_downward (inc : E → V → Prop) (f : V → ℕ → ℝ)
    (hsupport : ∀ v i j, i ≤ j → 0 < f v j → 0 < f v i)
    {S T : Finset E} (hST : S ⊆ T) (hT : Feasible inc f T) : Feasible inc f S := by
  intro v
  exact hsupport v _ _ (selectedDegree_mono inc hST v) (hT v)

@[simp] theorem feasible_empty (inc : E → V → Prop) (f : V → ℕ → ℝ)
    (hf0 : ∀ v, 0 < f v 0) : Feasible inc f ∅ := by
  intro v
  simpa using hf0 v

/-- Casting the real subset sum gives precisely its complex evaluation. -/
theorem partition_ofReal (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) :
    partition inc edges (fun v k => (f v k : ℂ)) (fun e => (x e : ℂ)) =
      ((partition inc edges f x : ℝ) : ℂ) := by
  simp [partition, weight, signatureWeight, Complex.ofReal_sum, Complex.ofReal_prod]

theorem partition_complex_ne_zero (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e) :
    partition inc edges (fun v k => (f v k : ℂ)) (fun e => (x e : ℂ)) ≠ 0 := by
  rw [partition_ofReal]
  exact_mod_cast (partition_pos inc edges f x hf hf0 hx).ne'

section Graph
variable [DecidableEq V]

/-- Incidence for actual unordered simple-graph edges. -/
def graphIncidence (e : Sym2 V) (v : V) : Prop := v ∈ e

/-- The multivariate finite-simple-graph polynomial in equation
`eq:holant-short-Z`, with one independent activity per unordered edge. -/
def graphPartition [CommSemiring R] (G : SimpleGraph V)
    (f : V → ℕ → R) (z : Sym2 V → R) : R :=
  partition graphIncidence G.edgeFinset f z

theorem graphPartition_pos (G : SimpleGraph V) (f : V → ℕ → ℝ)
    (x : Sym2 V → ℝ) (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) : 0 < graphPartition G f x :=
  partition_pos graphIncidence G.edgeFinset f x hf hf0 hx

@[simp] theorem selectedDegree_graph (G : SimpleGraph V) (v : V) :
    selectedDegree graphIncidence G.edgeFinset v = G.degree v := by
  unfold selectedDegree
  convert G.card_incidenceFinset_eq_degree v using 2
  rw [G.incidenceFinset_eq_filter]
  congr 1

/-- The ambient-edge deletion representation is exactly actual graph deletion. -/
@[simp] theorem graphPartition_delete [CommSemiring R] (G : SimpleGraph V)
    (f : V → ℕ → R) (z : Sym2 V → R) (e : Sym2 V) :
    graphPartition (G.deleteEdges {e}) f z =
      partition graphIncidence (G.edgeFinset.erase e) f z := by
  unfold graphPartition
  congr 1
  ext a
  simp [and_comm]

/-- In a simple graph the removed normalization is precisely the product of
the two endpoint first entries. -/
theorem graph_childCoefficient [Field R] (f : V → ℕ → R) (u v : V) (huv : u ≠ v) :
    childCoefficient graphIncidence f s(u, v) = f u 1 * f v 1 := by
  unfold childCoefficient graphIncidence
  have hmem (w : V) : w ∈ s(u, v) ↔ w ∈ ({u, v} : Finset V) := by
    simp [Sym2.mem_iff]
  simp_rw [hmem]
  rw [Finset.prod_ite_mem_eq, Finset.prod_pair huv]

theorem graphPartition_normalized_deletion [Field R] (G : SimpleGraph V)
    (f : V → ℕ → R) (z : Sym2 V → R) (u v : V) (huv : G.Adj u v)
    (hu : f u 1 ≠ 0) (hv : f v 1 ≠ 0) :
    graphPartition G f z = graphPartition (G.deleteEdges {s(u, v)}) f z +
      z s(u, v) * (f u 1 * f v 1) *
        graphPartition (G.deleteEdges {s(u, v)})
          (normalizedChildSignature graphIncidence f s(u, v)) z := by
  rw [graphPartition_delete, graphPartition_delete, graphPartition,
    partition_normalized_deletion graphIncidence G.edgeFinset f z s(u, v)
      (by simpa using huv) (by
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hu
        · exact hv), graph_childCoefficient f u v huv.ne]

end Graph
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Model


/-! ===== transplanted module ZeroFreeness.Holant.Separator ===== -/
section
set_option autoImplicit true


/-!
# Exact finite-subset separator expansion for Holant

Interior, shell, and exterior are arbitrary disjoint edge finsets.  The only
geometric hypothesis is that no vertex is incident to both an interior and an
exterior edge.  All identities are derived from the actual partition sum.
-/

namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E R : Type*} [Fintype V] [DecidableEq E]

/-- Splitting selected subsets along a disjoint union is a genuine bijection. -/
theorem sum_powerset_union [AddCommMonoid R] (A B : Finset E) (hAB : Disjoint A B)
    (F : Finset E → R) :
    (∑ T ∈ (A ∪ B).powerset, F T) =
      ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, F (a ∪ b) := by
  rw [← Finset.sum_product A.powerset B.powerset (fun p : Finset E × Finset E => F (p.1 ∪ p.2))]
  apply Finset.sum_bij' (fun T _ => (T ∩ A, T ∩ B)) (fun p _ => p.1 ∪ p.2)
  · intro T _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
  · intro T hT
    exact (Finset.inter_union_distrib_left T A B).symm.trans
      (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT))
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ha' := Finset.mem_powerset.mp ha
    have hb' := Finset.mem_powerset.mp hb
    apply Prod.ext
    · ext e
      have hd := Finset.disjoint_left.mp hAB
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hA⟩
        · exact h
        · exact (hd hA (hb' h)).elim
      · intro h
        exact ⟨Or.inl h, ha' h⟩
    · ext e
      have hd := Finset.disjoint_left.mp hAB
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hB⟩
        · exact (hd (ha' h) hB).elim
        · exact h
      · intro h
        exact ⟨Or.inr h, hb' h⟩
  · intro T hT
    congr 1
    exact ((Finset.inter_union_distrib_left T A B).symm.trans
      (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT))).symm

theorem selectedDegree_union (inc : E → V → Prop) (A B : Finset E)
    (hAB : Disjoint A B) (v : V) :
    selectedDegree inc (A ∪ B) v = selectedDegree inc A v + selectedDegree inc B v := by
  unfold selectedDegree
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- Geometric separator condition: an interior and exterior edge cannot meet. -/
def EdgeSeparated (inc : E → V → Prop) (I O : Finset E) : Prop :=
  ∀ v, ∀ a ∈ I, ∀ b ∈ O, inc a v → inc b v → False

/-- A vertex belongs to the exterior precisely when it touches an exterior edge. -/
def ExteriorVertex (inc : E → V → Prop) (O : Finset E) (v : V) : Prop :=
  ∃ b ∈ O, inc b v

theorem selectedDegree_eq_zero_of_no_incidence (inc : E → V → Prop)
    (S : Finset E) (v : V) (h : ∀ e ∈ S, ¬ inc e v) : selectedDegree inc S v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact h e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2

theorem inside_degree_zero (inc : E → V → Prop) (I O A : Finset E)
    (hsep : EdgeSeparated inc I O) (hA : A ⊆ I) (v : V)
    (hv : ExteriorVertex inc O v) : selectedDegree inc A v = 0 := by
  obtain ⟨b, hb, hbi⟩ := hv
  exact selectedDegree_eq_zero_of_no_incidence inc A v
    (fun a ha hai => hsep v a (hA ha) b hb hai hbi)

theorem outside_degree_zero (inc : E → V → Prop) (O B : Finset E)
    (hB : B ⊆ O) (v : V) (hv : ¬ ExteriorVertex inc O v) :
    selectedDegree inc B v = 0 :=
  selectedDegree_eq_zero_of_no_incidence inc B v (fun b hb hbi => hv ⟨b, hB hb, hbi⟩)

section Field
variable [Field R]

/-- The scalar-normalized exterior residual signature.  Vertices not touching
an exterior edge have the neutral signature and contribute no factor. -/
def exteriorSignature (inc : E → V → Prop) (O ξ : Finset E) (f : V → ℕ → R) :
    V → ℕ → R := fun v k =>
  if ExteriorVertex inc O v then
    f v (selectedDegree inc ξ v + k) / f v (selectedDegree inc ξ v)
  else 1

/-- The removed normalization constants belong to the inside coefficient. -/
def interiorSignature (inc : E → V → Prop) (O ξ : Finset E) (f : V → ℕ → R) :
    V → ℕ → R := fun v k =>
  if ExteriorVertex inc O v then f v (selectedDegree inc ξ v)
  else f v (selectedDegree inc ξ v + k)

/-- The paper's `D_ξ`: shell monomial times the remaining interior sum. -/
def separatorCoefficient (inc : E → V → Prop) (I O ξ : Finset E)
    (f : V → ℕ → R) (z : E → R) : R :=
  (∏ e ∈ ξ, z e) * partition inc I (interiorSignature inc O ξ f) z

/-- Exact factorization of a single selected-subset monomial.  The zero-tail
hypothesis handles impossible shell assignments without dividing by zero. -/
theorem separator_weight_factorization (inc : E → V → Prop) (I O ξ A B : Finset E)
    (f : V → ℕ → R) (z : E → R) (hsep : EdgeSeparated inc I O)
    (hA : A ⊆ I) (hB : B ⊆ O) (hξA : Disjoint ξ A)
    (hξB : Disjoint ξ B) (hAB : Disjoint A B)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0) :
    weight inc f z (ξ ∪ (A ∪ B)) =
      (∏ e ∈ ξ, z e) * weight inc (interiorSignature inc O ξ f) z A *
        weight inc (exteriorSignature inc O ξ f) z B := by
  have hsig : signatureWeight inc f (ξ ∪ (A ∪ B)) =
      signatureWeight inc (interiorSignature inc O ξ f) A *
        signatureWeight inc (exteriorSignature inc O ξ f) B := by
    rw [signatureWeight, signatureWeight, signatureWeight, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [selectedDegree_union inc ξ (A ∪ B) (Finset.disjoint_union_right.mpr ⟨hξA, hξB⟩),
      selectedDegree_union inc A B hAB]
    by_cases hv : ExteriorVertex inc O v
    · rw [inside_degree_zero inc I O A hsep hA v hv]
      simp only [zero_add, interiorSignature, exteriorSignature, if_pos hv]
      by_cases hf : f v (selectedDegree inc ξ v) = 0
      · rw [hf, zero_mul, htail v _ _ hf]
      · exact (mul_div_cancel₀ _ hf).symm
    · rw [outside_degree_zero inc O B hB v hv]
      simp [interiorSignature, exteriorSignature, hv]
  unfold weight
  rw [hsig, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hξA, hξB⟩),
    Finset.prod_union hAB]
  ring

/-- The actual partition function splits into the shell coefficients and
normalized exterior partitions, with all edge activities independent. -/
theorem partition_separator (inc : E → V → Prop) (I S O : Finset E)
    (f : V → ℕ → R) (z : E → R) (hSI : Disjoint S I) (hSO : Disjoint S O)
    (hIO : Disjoint I O) (hsep : EdgeSeparated inc I O)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0) :
    partition inc (S ∪ (I ∪ O)) f z =
      ∑ ξ ∈ S.powerset, separatorCoefficient inc I O ξ f z *
        partition inc O (exteriorSignature inc O ξ f) z := by
  unfold partition
  rw [sum_powerset_union S (I ∪ O) (Finset.disjoint_union_right.mpr ⟨hSI, hSO⟩)]
  apply Finset.sum_congr rfl
  intro ξ hξ
  rw [sum_powerset_union I O hIO]
  simp_rw [separatorCoefficient, partition, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := O.powerset)]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  have hξ' := Finset.mem_powerset.mp hξ
  have hA' := Finset.mem_powerset.mp hA
  have hB' := Finset.mem_powerset.mp hB
  exact separator_weight_factorization inc I O ξ A B f z hsep hA' hB'
    (hSI.mono hξ' hA') (hSO.mono hξ' hB') (hIO.mono hA' hB') htail

/-- Conditioning the root does not change any exterior signature when its
endpoints are separated from exterior edges.  Thus the exterior is common to
both root children as an exact function, not merely at the base point. -/
theorem exteriorSignature_child_eq (inc : E → V → Prop) (O ξ : Finset E)
    (f : V → ℕ → R) (e : E)
    (hroot : ∀ v, ExteriorVertex inc O v → ¬ inc e v) :
    exteriorSignature inc O ξ (normalizedChildSignature inc f e) =
      exteriorSignature inc O ξ f := by
  funext v k
  unfold exteriorSignature
  split_ifs with hv
  · simp only [normalizedChildSignature, if_neg (hroot v hv)]
  · rfl

/-- Disconnected edge components factor exactly for normalized signatures. -/
theorem partition_disjoint_factorization (inc : E → V → Prop) (I O : Finset E)
    (f : V → ℕ → R) (z : E → R) (hIO : Disjoint I O)
    (hsep : EdgeSeparated inc I O) (hf0 : ∀ v, f v 0 = 1) :
    partition inc (I ∪ O) f z = partition inc I f z * partition inc O f z := by
  unfold partition
  rw [sum_powerset_union I O hIO, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  have hA' := Finset.mem_powerset.mp hA
  have hB' := Finset.mem_powerset.mp hB
  have hd := hIO.mono hA' hB'
  have hsig : signatureWeight inc f (A ∪ B) = signatureWeight inc f A * signatureWeight inc f B := by
    simp only [signatureWeight, selectedDegree_union inc A B hd, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : ExteriorVertex inc O v
    · rw [inside_degree_zero inc I O A hsep hA' v hv, zero_add, hf0, one_mul]
    · rw [outside_degree_zero inc O B hB' v hv, add_zero, hf0, mul_one]
  simp only [weight, hsig, Finset.prod_union hd]
  ring

/-- Structural survival of a shell assignment; no activity occurs in this test. -/
def ShellSurvives (inc : E → V → Prop) (f : V → ℕ → R) (ξ : Finset E) : Prop :=
  ∀ v, f v (selectedDegree inc ξ v) ≠ 0

theorem exteriorSignature_zero (inc : E → V → Prop) (O ξ : Finset E)
    (f : V → ℕ → R) (hξ : ShellSurvives inc f ξ) (v : V) :
    exteriorSignature inc O ξ f v 0 = 1 := by
  unfold exteriorSignature
  split_ifs
  · simp only [add_zero, div_self (hξ v)]
  · rfl

/-- A structurally impossible shell has coefficient zero as an identity in
all activities, even though no activity has been divided out. -/
theorem separatorCoefficient_zero_of_not_survives (inc : E → V → Prop)
    (I O ξ : Finset E) (f : V → ℕ → R) (z : E → R)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0)
    (hξ : ¬ ShellSurvives inc f ξ) : separatorCoefficient inc I O ξ f z = 0 := by
  have hex : ∃ v, f v (selectedDegree inc ξ v) = 0 := by
    simpa [ShellSurvives] using hξ
  obtain ⟨v, hv⟩ := hex
  unfold separatorCoefficient
  suffices partition inc I (interiorSignature inc O ξ f) z = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro A _
  unfold weight signatureWeight
  have hp : (∏ w, interiorSignature inc O ξ f w (selectedDegree inc A w)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    unfold interiorSignature
    split_ifs
    · exact hv
    · exact htail v _ _ hv
  rw [hp, zero_mul]

/-- Removing the structurally impossible assignments yields exactly the common
shell domain used in the paper; assignments with zero real activity remain. -/
theorem partition_separator_surviving (inc : E → V → Prop) (I S O : Finset E)
    (f : V → ℕ → R) (z : E → R) (hSI : Disjoint S I) (hSO : Disjoint S O)
    (hIO : Disjoint I O) (hsep : EdgeSeparated inc I O)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0) :
    partition inc (S ∪ (I ∪ O)) f z =
      ∑ ξ ∈ S.powerset.filter (ShellSurvives inc f),
        separatorCoefficient inc I O ξ f z *
          partition inc O (exteriorSignature inc O ξ f) z := by
  rw [partition_separator inc I S O f z hSI hSO hIO hsep htail]
  symm
  apply Finset.sum_filter_of_ne
  intro ξ _ hne
  by_contra hξ
  exact hne (by rw [separatorCoefficient_zero_of_not_survives inc I O ξ f z htail hξ,
    zero_mul])

end Field
section Real

/-- All shell coefficients are nonnegative on the nonnegative orthant. -/
theorem separatorCoefficient_nonneg (inc : E → V → Prop) (I O ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hxI : ∀ e ∈ I, 0 ≤ x e) (hxξ : ∀ e ∈ ξ, 0 ≤ x e) :
    0 ≤ separatorCoefficient inc I O ξ f x := by
  unfold separatorCoefficient
  apply mul_nonneg (Finset.prod_nonneg hxξ)
  apply Finset.sum_nonneg
  intro A hA
  apply weight_nonneg inc I _ x _ hxI (Finset.mem_powerset.mp hA)
  intro v k
  unfold interiorSignature
  split_ifs <;> apply hf

/-- The all-zero shell coefficient contains the all-zero interior summand,
which is exactly one.  This is the additive-response denominator bound. -/
theorem separatorCoefficient_empty_ge_one (inc : E → V → Prop) (I O : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, f v 0 = 1) (hxI : ∀ e ∈ I, 0 ≤ x e) :
    1 ≤ separatorCoefficient inc I O ∅ f x := by
  simp only [separatorCoefficient, Finset.prod_empty, one_mul]
  apply normalized_partition_ge_one inc I _ x _ _ hxI
  · intro v k
    unfold interiorSignature
    split_ifs <;> apply hf
  · intro v
    simp [interiorSignature, hf0]

/-- A residual shift cannot increase the exterior partition at a nonnegative
base point.  The common exterior at the empty shell supplies the denominator. -/
theorem exterior_partition_le_empty (inc : E → V → Prop) (O ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, f v 0 = 1) (hxO : ∀ e ∈ O, 0 ≤ x e)
    (hshift : ∀ v t k, f v (t + k) / f v t ≤ f v k) :
    partition inc O (exteriorSignature inc O ξ f) x ≤
      partition inc O (exteriorSignature inc O ∅ f) x := by
  refine partition_mono_signatures inc O _ x _ ?_ hxO ?_
  · intro v k
    unfold exteriorSignature
    split_ifs
    · exact div_nonneg (hf v _) (hf v _)
    · exact zero_le_one
  · intro v k _
    unfold exteriorSignature
    split_ifs
    · simpa only [selectedDegree_empty, zero_add, hf0, div_one] using
        hshift v (selectedDegree inc ξ v) k
    · exact le_rfl

theorem exterior_partition_nonneg (inc : E → V → Prop) (O ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hxO : ∀ e ∈ O, 0 ≤ x e) :
    0 ≤ partition inc O (exteriorSignature inc O ξ f) x := by
  apply Finset.sum_nonneg
  intro B hB
  apply weight_nonneg inc O _ x _ hxO (Finset.mem_powerset.mp hB)
  intro v k
  unfold exteriorSignature
  split_ifs
  · exact div_nonneg (hf v _) (hf v _)
  · exact zero_le_one

/-- The real parent partition dominates every normalized exterior.  Therefore
an absolute error in a separator coefficient is not magnified by dividing by
the real parent partition. -/
theorem exterior_partition_le_parent (inc : E → V → Prop) (I S O ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hSI : Disjoint S I) (hSO : Disjoint S O)
    (hIO : Disjoint I O) (hsep : EdgeSeparated inc I O)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, f v 0 = 1)
    (hxI : ∀ e ∈ I, 0 ≤ x e) (hxS : ∀ e ∈ S, 0 ≤ x e)
    (hxO : ∀ e ∈ O, 0 ≤ x e)
    (hshift : ∀ v t k, f v (t + k) / f v t ≤ f v k) :
    partition inc O (exteriorSignature inc O ξ f) x ≤ partition inc (S ∪ (I ∪ O)) f x := by
  have hext0 := exterior_partition_nonneg inc O ∅ f x hf hxO
  calc
    partition inc O (exteriorSignature inc O ξ f) x ≤
        partition inc O (exteriorSignature inc O ∅ f) x :=
      exterior_partition_le_empty inc O ξ f x hf hf0 hxO hshift
    _ ≤ separatorCoefficient inc I O ∅ f x *
        partition inc O (exteriorSignature inc O ∅ f) x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (separatorCoefficient_empty_ge_one inc I O f x hf hf0 hxI) hext0
    _ ≤ partition inc (S ∪ (I ∪ O)) f x := by
      rw [partition_separator inc I S O f x hSI hSO hIO hsep htail]
      apply Finset.single_le_sum (f := fun η => separatorCoefficient inc I O η f x *
        partition inc O (exteriorSignature inc O η f) x) _ (Finset.empty_mem_powerset S)
      intro η hη
      apply mul_nonneg
      · exact separatorCoefficient_nonneg inc I O η f x hf hxI
          (fun e he => hxS e (Finset.mem_powerset.mp hη he))
      · exact exterior_partition_nonneg inc O η f x hf hxO

end Real
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Separator


/-! ===== transplanted module ZeroFreeness.Holant.ResidualModel ===== -/
section
set_option autoImplicit true


/-!
# Actual residual Holant instances

This module connects signature log-concavity to the finite-subset partition
semantics.  Child instances contain actual signatures of the deleted graph's
arity.  Zero-tail, normalized child monotonicity, separator factorization and
residual-family closure are conclusions of the signature definitions.
-/

namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq E]

def realValues (f : V → Signature) : V → ℕ → ℝ := fun v => (f v).value

def complexValues (f : V → Signature) : V → ℕ → ℂ := fun v k => ((f v).value k : ℂ)

theorem signature_zero_tail (f : V → Signature) (v : V) (j k : ℕ)
    (hj : realValues f v j = 0) : realValues f v (j + k) = 0 :=
  (f v).zero_of_zero_le hj (Nat.le_add_right _ _)

theorem signature_complex_zero_tail (f : V → Signature) (v : V) (j k : ℕ)
    (hj : complexValues f v j = 0) : complexValues f v (j + k) = 0 := by
  have hr : (f v).value j = 0 := by simpa only [complexValues, Complex.ofReal_eq_zero] using hj
  simpa only [complexValues, Complex.ofReal_eq_zero] using
    (f v).zero_of_zero_le hr (Nat.le_add_right j k)

/-- The shift comparison also holds when the denominator is zero. -/
theorem signature_shift_le (f : V → Signature) (hnorm : ∀ v, (f v).value 0 = 1)
    (v : V) (t k : ℕ) : realValues f v (t + k) / realValues f v t ≤ realValues f v k := by
  by_cases ht : (f v).value t = 0
  · simp only [realValues, ht, div_zero]
    exact (f v).nonneg k
  · exact (f v).shift_monotonicity (hnorm v)
      (lt_of_le_of_ne ((f v).nonneg t) (Ne.symm ht))

theorem shell_survives_iff_feasible (inc : E → V → Prop) (f : V → Signature) (ξ : Finset E) :
    ShellSurvives inc (complexValues f) ξ ↔ Feasible inc (realValues f) ξ := by
  constructor
  · intro h v
    have hn : (f v).value (selectedDegree inc ξ v) ≠ 0 := by
      simpa only [complexValues, Complex.ofReal_ne_zero] using h v
    exact lt_of_le_of_ne ((f v).nonneg _) (Ne.symm hn)
  · intro h v
    simpa only [complexValues, realValues, Complex.ofReal_ne_zero] using (h v).ne'

/-- A shell is structurally feasible exactly when it admits a structurally
feasible completion.  Initial support permits deleting every completion edge. -/
theorem signature_feasible_iff_completion (inc : E → V → Prop) (f : V → Signature)
    (I O ξ : Finset E) :
    Feasible inc (realValues f) ξ ↔
      ∃ A ∈ I.powerset, ∃ B ∈ O.powerset, Feasible inc (realValues f) (ξ ∪ (A ∪ B)) := by
  constructor
  · intro h
    exact ⟨∅, Finset.empty_mem_powerset I, ∅, Finset.empty_mem_powerset O, by simpa using h⟩
  · rintro ⟨A, _, B, _, h⟩
    exact feasible_downward inc (realValues f)
      (fun v _ _ hij hj => (f v).initial_support hij hj) (Finset.subset_union_left) h

/-- The actual multivariate partition is continuous jointly in all activities. -/
theorem partition_continuous (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℂ) : Continuous (fun z : E → ℂ => partition inc edges f z) := by
  unfold partition weight
  fun_prop

/-- A finite incidence instance carries signatures of exactly the actual degrees. -/
structure Instance (V E : Type*) [Fintype V] [DecidableEq E] where
  incidence : E → V → Prop
  edges : Finset E
  signature : V → Signature
  arity_eq : ∀ v, (signature v).arity = selectedDegree incidence edges v

/-- Normalized instances are the inductively closed class used in the proof. -/
structure NormalizedInstance (V E : Type*) [Fintype V] [DecidableEq E]
    extends Instance V E where
  normalized : ∀ v, (signature v).value 0 = 1

namespace Instance

def realPartition (H : Instance V E) (x : E → ℝ) : ℝ :=
  partition H.incidence H.edges (realValues H.signature) x

def complexPartition (H : Instance V E) (z : E → ℂ) : ℂ :=
  partition H.incidence H.edges (complexValues H.signature) z

theorem realPartition_pos (H : Instance V E) (x : E → ℝ)
    (hx : ∀ e ∈ H.edges, 0 ≤ x e) : 0 < H.realPartition x :=
  partition_pos H.incidence H.edges _ x (fun v k => (H.signature v).nonneg k)
    (fun v => (H.signature v).zero_pos) hx

theorem complexPartition_ofReal (H : Instance V E) (x : E → ℝ) :
    H.complexPartition (fun e => (x e : ℂ)) = (H.realPartition x : ℂ) :=
  partition_ofReal H.incidence H.edges (realValues H.signature) x

theorem complexPartition_real_ne_zero (H : Instance V E) (x : E → ℝ)
    (hx : ∀ e ∈ H.edges, 0 ≤ x e) : H.complexPartition (fun e => (x e : ℂ)) ≠ 0 := by
  rw [H.complexPartition_ofReal]
  exact_mod_cast (H.realPartition_pos x hx).ne'

theorem complexPartition_continuous (H : Instance V E) : Continuous H.complexPartition :=
  partition_continuous H.incidence H.edges (complexValues H.signature)

/-- Convert any graph with matching arities to the finite-incidence semantics. -/
def ofGraph [DecidableEq V] (G : SimpleGraph V) (f : V → Signature)
    (harity : ∀ v, (f v).arity = G.degree v) : Instance V (Sym2 V) where
  incidence := graphIncidence
  edges := G.edgeFinset
  signature := f
  arity_eq v := (harity v).trans (selectedDegree_graph G v).symm

@[simp] theorem ofGraph_complexPartition [DecidableEq V] (G : SimpleGraph V)
    (f : V → Signature) (harity : ∀ v, (f v).arity = G.degree v) (z : Sym2 V → ℂ) :
    (ofGraph G f harity).complexPartition z = graphPartition G (complexValues f) z := rfl

/-- Normalize every vertex at zero without changing the graph or its activities. -/
def normalize (H : Instance V E) : NormalizedInstance V E where
  incidence := H.incidence
  edges := H.edges
  signature v := (H.signature v).normalizedResidual 0 (H.signature v).arity
    (by omega) (H.signature v).zero_pos
  arity_eq v := H.arity_eq v
  normalized v := (H.signature v).normalizedResidual_zero 0 (H.signature v).arity
    (by omega) (H.signature v).zero_pos

theorem normalize_value (H : Instance V E) (v : V) (k : ℕ) :
    (H.normalize.signature v).value k = (H.signature v).value k / (H.signature v).value 0 := by
  by_cases hk : k ≤ (H.signature v).arity
  · simp [normalize, Signature.normalizedResidual, hk]
  · have hz := (H.signature v).outside k (by omega)
    simp [normalize, Signature.normalizedResidual, hk, hz]

/-- Exact original-to-normalized conversion, as an identity for independent
complex activities, with a positive activity-independent scalar. -/
theorem complexPartition_normalize (H : Instance V E) (z : E → ℂ) :
    H.complexPartition z = (∏ v, ((H.signature v).value 0 : ℂ)) *
      H.normalize.toInstance.complexPartition z := by
  unfold complexPartition
  rw [partition_normalization H.incidence H.edges (complexValues H.signature) z
    (fun v => by simpa only [complexValues, Complex.ofReal_ne_zero] using (H.signature v).zero_pos.ne')]
  congr 1
  apply congrArg (fun f => partition H.incidence H.edges f z)
  funext v k
  simpa only [normalizedSignature, complexValues, Complex.ofReal_div] using
    congrArg Complex.ofReal (H.normalize_value v k).symm

theorem normalization_scalar_pos (H : Instance V E) :
    0 < ∏ v, (H.signature v).value 0 :=
  Finset.prod_pos (fun v _ => (H.signature v).zero_pos)

theorem normalize_family (H : Instance V E) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ F) (v : V) : H.normalize.signature v ∈ residualFamily F := by
  apply (mem_residualFamily F _).2
  exact ⟨H.signature v, hF v, 0, (H.signature v).arity, by omega,
    (H.signature v).zero_pos, rfl⟩

end Instance

namespace NormalizedInstance

/-- Restrict to any subset of free edges, retaining normalized zero-pinned
residual signatures at every vertex. -/
def restrict (H : NormalizedInstance V E) (A : Finset E) (hA : A ⊆ H.edges) :
    NormalizedInstance V E where
  incidence := H.incidence
  edges := A
  signature v := (H.signature v).normalizedResidual 0 (selectedDegree H.incidence A v)
    (by rw [H.arity_eq]; simpa using selectedDegree_mono H.incidence hA v)
    (H.signature v).zero_pos
  arity_eq _ := rfl
  normalized v := (H.signature v).normalizedResidual_zero 0 _ _ _

theorem restrict_complexPartition (H : NormalizedInstance V E) (A : Finset E)
    (hA : A ⊆ H.edges) (z : E → ℂ) :
    (H.restrict A hA).toInstance.complexPartition z =
      partition H.incidence A (complexValues H.signature) z := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence A v at hk
  simp [complexValues, restrict, Signature.normalizedResidual, hk, H.normalized]

theorem restrict_family (H : NormalizedInstance V E) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (A : Finset E) (hA : A ⊆ H.edges) (v : V) :
    (H.restrict A hA).signature v ∈ residualFamily F := by
  apply residualFamily_closed F (hF v)
  refine ⟨0, selectedDegree H.incidence A v, ?_, (H.signature v).zero_pos, rfl⟩
  rw [H.arity_eq]
  simpa only [zero_add] using selectedDegree_mono H.incidence hA v

/-- The restricted zero-child is represented by an actual residual signature. -/
def zeroChild (H : NormalizedInstance V E) (e : E) : NormalizedInstance V E where
  incidence := H.incidence
  edges := H.edges.erase e
  signature v := (H.signature v).normalizedResidual 0
    (selectedDegree H.incidence (H.edges.erase e) v)
    (by rw [H.arity_eq]; simpa using selectedDegree_mono H.incidence (Finset.erase_subset e H.edges) v)
    (H.signature v).zero_pos
  arity_eq _ := rfl
  normalized v := (H.signature v).normalizedResidual_zero 0 _ _ _

@[simp] theorem zeroChild_edges (H : NormalizedInstance V E) (e : E) :
    (H.zeroChild e).edges = H.edges.erase e := rfl

theorem zeroChild_card_lt (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges) :
    (H.zeroChild e).edges.card < H.edges.card := Finset.card_erase_lt_of_mem he

/-- Structural survival depends solely on signature first entries. -/
def OneSurvives (H : NormalizedInstance V E) (e : E) : Prop :=
  ∀ v, H.incidence e v → 0 < (H.signature v).value 1

/-- Deleting a present edge removes one incident input at each endpoint. -/
theorem deletion_degree (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges) (v : V) :
    selectedDegree H.incidence (H.edges.erase e) v + (if H.incidence e v then 1 else 0) =
      (H.signature v).arity := by
  rw [H.arity_eq, ← selectedDegree_insert H.incidence e (H.edges.erase e)
    (Finset.notMem_erase e H.edges), Finset.insert_erase he]

/-- The normalized one-child is defined independently of the edge activity,
including at a zero base activity. -/
def oneChild (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) : NormalizedInstance V E where
  incidence := H.incidence
  edges := H.edges.erase e
  signature v := (H.signature v).normalizedResidual (if H.incidence e v then 1 else 0)
    (selectedDegree H.incidence (H.edges.erase e) v)
    (by have h := H.deletion_degree e he v; omega)
    (by split_ifs with hv; exact hs v hv; exact (H.signature v).zero_pos)
  arity_eq _ := rfl
  normalized v := (H.signature v).normalizedResidual_zero _ _ _ _

@[simp] theorem oneChild_edges (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) :
    (H.oneChild e he hs).edges = H.edges.erase e := rfl

theorem zeroChild_family (H : NormalizedInstance V E) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (e : E) (v : V) :
    (H.zeroChild e).signature v ∈ residualFamily F := by
  apply residualFamily_closed F (hF v)
  refine ⟨0, selectedDegree H.incidence (H.edges.erase e) v, ?_, (H.signature v).zero_pos, rfl⟩
  rw [H.arity_eq]
  simpa only [zero_add] using selectedDegree_mono H.incidence (Finset.erase_subset e H.edges) v

theorem oneChild_family (H : NormalizedInstance V E) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (v : V) :
    (H.oneChild e he hs).signature v ∈ residualFamily F := by
  apply residualFamily_closed F (hF v)
  refine ⟨if H.incidence e v then 1 else 0, selectedDegree H.incidence (H.edges.erase e) v, ?_, ?_, rfl⟩
  · have hd := H.deletion_degree e he v
    omega
  · split_ifs with hv
    · exact hs v hv
    · exact (H.signature v).zero_pos

theorem zeroChild_realPartition (H : NormalizedInstance V E) (e : E) (x : E → ℝ) :
    (H.zeroChild e).toInstance.realPartition x =
      partition H.incidence (H.edges.erase e) (realValues H.signature) x := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence (H.edges.erase e) v at hk
  simp [realValues, zeroChild, Signature.normalizedResidual, hk, H.normalized]

theorem zeroChild_complexPartition (H : NormalizedInstance V E) (e : E) (z : E → ℂ) :
    (H.zeroChild e).toInstance.complexPartition z =
      partition H.incidence (H.edges.erase e) (complexValues H.signature) z := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence (H.edges.erase e) v at hk
  simp [complexValues, zeroChild, Signature.normalizedResidual, hk, H.normalized]

theorem oneChild_realPartition (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (x : E → ℝ) :
    (H.oneChild e he hs).toInstance.realPartition x =
      partition H.incidence (H.edges.erase e) (normalizedChildSignature H.incidence
        (realValues H.signature) e) x := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence (H.edges.erase e) v at hk
  by_cases hv : H.incidence e v
  · simp [realValues, oneChild, Signature.normalizedResidual, normalizedChildSignature,
      hk, hv, Nat.add_comm]
  · simp [realValues, oneChild, Signature.normalizedResidual, normalizedChildSignature,
      hk, hv, H.normalized]

theorem oneChild_complexPartition (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (z : E → ℂ) :
    (H.oneChild e he hs).toInstance.complexPartition z =
      partition H.incidence (H.edges.erase e) (normalizedChildSignature H.incidence
        (complexValues H.signature) e) z := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence (H.edges.erase e) v at hk
  by_cases hv : H.incidence e v
  · simp [complexValues, oneChild, Signature.normalizedResidual, normalizedChildSignature,
      hk, hv, Nat.add_comm]
  · simp [complexValues, oneChild, Signature.normalizedResidual, normalizedChildSignature,
      hk, hv, H.normalized]

/-- The exact normalized deletion recursion for actual residual child instances. -/
theorem complexPartition_deletion (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (z : E → ℂ) :
    H.toInstance.complexPartition z = (H.zeroChild e).toInstance.complexPartition z +
      z e * childCoefficient H.incidence (complexValues H.signature) e *
        (H.oneChild e he hs).toInstance.complexPartition z := by
  rw [H.zeroChild_complexPartition, H.oneChild_complexPartition]
  exact partition_normalized_deletion H.incidence H.edges _ z e he
    (fun v hv => by simpa only [complexValues, Complex.ofReal_ne_zero] using (hs v hv).ne')

theorem realPartition_deletion (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (x : E → ℝ) :
    H.toInstance.realPartition x = (H.zeroChild e).toInstance.realPartition x +
      x e * childCoefficient H.incidence (realValues H.signature) e *
        (H.oneChild e he hs).toInstance.realPartition x := by
  rw [H.zeroChild_realPartition, H.oneChild_realPartition]
  exact partition_normalized_deletion H.incidence H.edges _ x e he
    (fun v hv => (hs v hv).ne')

/-- Actual normalized child monotonicity, now derived from log-concavity. -/
theorem child_partition_le (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    (H.oneChild e he hs).toInstance.realPartition x ≤
      (H.zeroChild e).toInstance.realPartition x := by
  rw [H.oneChild_realPartition, H.zeroChild_realPartition]
  apply ZeroFreeness.Holant.child_partition_le H.incidence H.edges (realValues H.signature) x e
    (fun v k => (H.signature v).nonneg k) hx
  intro v k hv _
  exact (H.signature v).first_shift_le (H.normalized v) (hs v hv) k

/-- Non-surviving one-children have an identically zero unnormalized polynomial. -/
theorem shifted_partition_zero (H : NormalizedInstance V E) (e : E)
    (hs : ¬ H.OneSurvives e) (z : E → ℂ) :
    partition H.incidence (H.edges.erase e)
      (shiftedSignature H.incidence (complexValues H.signature) e) z = 0 := by
  simp only [OneSurvives, not_forall, not_lt] at hs
  obtain ⟨v, hv, hf⟩ := hs
  have hf0 : (H.signature v).value 1 = 0 := le_antisymm hf ((H.signature v).nonneg 1)
  apply ZeroFreeness.Holant.shifted_partition_zero
  refine ⟨v, hv, fun k => ?_⟩
  simpa only [complexValues, Complex.ofReal_eq_zero] using
    (H.signature v).zero_of_zero_le hf0 (show 1 ≤ k + 1 by omega)

theorem complexPartition_dead_edge (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : ¬ H.OneSurvives e) (z : E → ℂ) :
    H.toInstance.complexPartition z = (H.zeroChild e).toInstance.complexPartition z := by
  rw [H.zeroChild_complexPartition]
  unfold Instance.complexPartition
  rw [partition_deletion H.incidence H.edges _ z e he, H.shifted_partition_zero e hs,
    mul_zero, add_zero]

/-- Empty normalized instances have partition one, including isolated vertices. -/
@[simp] theorem complexPartition_empty (H : NormalizedInstance V E) (hE : H.edges = ∅)
    (z : E → ℂ) : H.toInstance.complexPartition z = 1 := by
  unfold Instance.complexPartition
  rw [hE, partition_empty]
  simp [complexValues, H.normalized]

/-- A separated component decomposition remains entirely within the actual
normalized residual class. -/
theorem complexPartition_components (H : NormalizedInstance V E) (I O : Finset E)
    (hI : I ⊆ H.edges) (hO : O ⊆ H.edges) (hcover : I ∪ O = H.edges)
    (hd : Disjoint I O) (hsep : EdgeSeparated H.incidence I O) (z : E → ℂ) :
    H.toInstance.complexPartition z =
      (H.restrict I hI).toInstance.complexPartition z *
        (H.restrict O hO).toInstance.complexPartition z := by
  rw [H.restrict_complexPartition, H.restrict_complexPartition]
  unfold Instance.complexPartition
  rw [← hcover]
  exact partition_disjoint_factorization H.incidence I O _ z hd hsep
    (fun v => by simp [complexValues, H.normalized])

/-- A structurally surviving shell produces actual normalized residual
signatures of exactly the exterior degrees. -/
def exteriorInstance (H : NormalizedInstance V E) (O ξ : Finset E)
    (hbound : ∀ v, selectedDegree H.incidence ξ v + selectedDegree H.incidence O v ≤
      (H.signature v).arity)
    (hξ : Feasible H.incidence (realValues H.signature) ξ) : NormalizedInstance V E where
  incidence := H.incidence
  edges := O
  signature v := (H.signature v).normalizedResidual (selectedDegree H.incidence ξ v)
    (selectedDegree H.incidence O v) (hbound v) (hξ v)
  arity_eq _ := rfl
  normalized v := (H.signature v).normalizedResidual_zero _ _ _ _

theorem exteriorInstance_family (H : NormalizedInstance V E) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (O ξ : Finset E)
    (hbound : ∀ v, selectedDegree H.incidence ξ v + selectedDegree H.incidence O v ≤
      (H.signature v).arity)
    (hξ : Feasible H.incidence (realValues H.signature) ξ) (v : V) :
    (H.exteriorInstance O ξ hbound hξ).signature v ∈ residualFamily F := by
  apply residualFamily_closed F (hF v)
  exact ⟨selectedDegree H.incidence ξ v, selectedDegree H.incidence O v, hbound v, hξ v, rfl⟩

/-- The arity bounds for the exterior follow from disjointness and the actual
parent degrees, without any extra structural assumption. -/
theorem exterior_bound (H : NormalizedInstance V E) (O ξ : Finset E)
    (hO : O ⊆ H.edges) (hξ : ξ ⊆ H.edges) (hd : Disjoint ξ O) (v : V) :
    selectedDegree H.incidence ξ v + selectedDegree H.incidence O v ≤
      (H.signature v).arity := by
  rw [H.arity_eq, ← selectedDegree_union H.incidence ξ O hd]
  exact selectedDegree_mono H.incidence (Finset.union_subset hξ hO) v

/-- The finite-sum exterior is the polynomial of an actual residual instance;
neutral isolated-vertex factors agree with its normalized zero entry. -/
theorem exteriorInstance_complexPartition (H : NormalizedInstance V E) (O ξ : Finset E)
    (hbound : ∀ v, selectedDegree H.incidence ξ v + selectedDegree H.incidence O v ≤
      (H.signature v).arity)
    (hξ : Feasible H.incidence (realValues H.signature) ξ) (z : E → ℂ) :
    (H.exteriorInstance O ξ hbound hξ).toInstance.complexPartition z =
      partition H.incidence O (exteriorSignature H.incidence O ξ (complexValues H.signature)) z := by
  apply partition_congr_signatures
  intro v k hk
  change k ≤ selectedDegree H.incidence O v at hk
  by_cases hv : ExteriorVertex H.incidence O v
  · simp [complexValues, exteriorInstance, Signature.normalizedResidual, exteriorSignature, hk, hv]
  · have hdeg := outside_degree_zero H.incidence O O (Finset.Subset.refl O) v hv
    have hk0 : k = 0 := by omega
    subst k
    simp [complexValues, exteriorInstance, Signature.normalizedResidual, exteriorSignature,
      hv, show (H.signature v).value (selectedDegree H.incidence ξ v) ≠ 0 from (hξ v).ne']

end NormalizedInstance
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ResidualModel


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.FinDist ===== -/
section
set_option autoImplicit true


/-!
# Finite distributions, couplings, and optimal transport cost

Foundations for the Wasserstein–Hamming machinery of the note
"A Self-Contained Hamming-CI Proof for the Antiferromagnetic Potts Model on the
Whole Interval" (Section 1 and Section 5).

We work with probability distributions on finite types, represented by real
weight functions.  `W d μ ν` is the optimal transport cost between `μ` and `ν`
for a cost function `d`, defined as an infimum over couplings; for `d` the
Hamming distance this is the quantity `W_Ham` of the paper.

Main results:

* `PottsCI.FinDist.W_le_cost`, `le_W`: the defining bounds of the infimum;
* `PottsCI.FinDist.W_triangle`: the triangle inequality, via the gluing
  construction `Coupling.glue`;
* `PottsCI.FinDist.W_bind_le`: transport between two one-step laws is bounded
  by the coupled average of pointwise transports;
* `PottsCI.FinDist.W_bind_contract`: a pointwise one-step contraction
  estimate lifts to arbitrary starting distributions;
* `PottsCI.FinDist.stationary_comparison`: Lemma 5.1 of the paper.
-/

namespace PottsCI

open Finset

variable {S : Type*} {T : Type*} {U : Type*} {S' : Type*} {T' : Type*}
variable [Fintype S] [Fintype T] [Fintype U] [Fintype S'] [Fintype T']

/-- A probability distribution on a finite type, with real weights. -/
@[ext]
structure FinDist (S : Type*) [Fintype S] where
  /-- The weight (probability mass) function. -/
  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

namespace FinDist

lemma le_one (μ : FinDist S) (x : S) : μ.w x ≤ 1 := by
  have h := Finset.single_le_sum (f := μ.w) (fun i _ => μ.nonneg i) (Finset.mem_univ x)
  simpa [μ.sum_one] using h

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniform (S : Type*) [Fintype S] [Nonempty S] : FinDist S where
  w := fun _ => (Fintype.card S : ℝ)⁻¹
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-- Point mass at `x₀`. -/
def pure [DecidableEq S] (x₀ : S) : FinDist S where
  w := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split <;> norm_num
  sum_one := by simp

/-- Push a distribution through a probability kernel: the law after one step of
the kernel `K` started from `μ`.  This is `μ P` in matrix notation. -/
def bind (μ : FinDist S) (K : S → FinDist T) : FinDist T where
  w := fun y => ∑ x, μ.w x * (K x).w y
  nonneg := fun y => Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact μ.sum_one

@[simp] lemma bind_w (μ : FinDist S) (K : S → FinDist T) (y : T) :
    (μ.bind K).w y = ∑ x, μ.w x * (K x).w y := rfl

/-- Mix a finite family of distributions with the given weights. -/
def mix {ι : Type*} (s : Finset ι) (p : ι → ℝ) (f : ι → FinDist S)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) : FinDist S where
  w := fun x => ∑ i ∈ s, p i * (f i).w x
  nonneg := fun x => Finset.sum_nonneg fun i hi => mul_nonneg (hp0 i hi) ((f i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, FinDist.sum_one, mul_one]
    exact hp1

@[simp] lemma mix_w {ι : Type*} (s : Finset ι) (p : ι → ℝ) (f : ι → FinDist S)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (x : S) :
    (mix s p f hp0 hp1).w x = ∑ i ∈ s, p i * (f i).w x := rfl

/-- A coupling of two finite distributions: a joint distribution with the
prescribed marginals. -/
structure Coupling (μ : FinDist S) (ν : FinDist T) where
  /-- The joint weight function. -/
  w : S → T → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  sum_row : ∀ x, ∑ y, w x y = μ.w x
  sum_col : ∀ y, ∑ x, w x y = ν.w y

namespace Coupling

variable {μ : FinDist S} {ν : FinDist T} {ρ : FinDist U}

/-- The product (independent) coupling. -/
def prod (μ : FinDist S) (ν : FinDist T) : Coupling μ ν where
  w := fun x y => μ.w x * ν.w y
  nonneg := fun x y => mul_nonneg (μ.nonneg x) (ν.nonneg y)
  sum_row := fun x => by rw [← Finset.mul_sum, ν.sum_one, mul_one]
  sum_col := fun y => by rw [← Finset.sum_mul, μ.sum_one, one_mul]

instance : Nonempty (Coupling μ ν) := ⟨prod μ ν⟩

/-- The diagonal coupling of a distribution with itself. -/
def diag [DecidableEq S] (α : FinDist S) : Coupling α α where
  w := fun x y => if y = x then α.w x else 0
  nonneg := fun x y => by
    split
    · exact α.nonneg x
    · exact le_rfl
  sum_row := fun x => by simp
  sum_col := fun y => by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      exact if_neg fun h => hxy h.symm
    · intro h
      exact absurd (Finset.mem_univ y) h

/-- Total mass of a coupling is `1`. -/
lemma total_mass (γ : Coupling μ ν) : ∑ x, ∑ y, γ.w x y = 1 := by
  simp_rw [γ.sum_row]; exact μ.sum_one

/-- If a column has zero marginal then the whole column vanishes. -/
lemma eq_zero_of_col (γ : Coupling μ ν) {y : T} (hy : ν.w y = 0) (x : S) : γ.w x y = 0 := by
  have h0 : ∑ x, γ.w x y = 0 := by rw [γ.sum_col y, hy]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => γ.nonneg i y)).mp h0 x (Finset.mem_univ x)

/-- If a row has zero marginal then the whole row vanishes. -/
lemma eq_zero_of_row (γ : Coupling μ ν) {x : S} (hx : μ.w x = 0) (y : T) : γ.w x y = 0 := by
  have h0 : ∑ y, γ.w x y = 0 := by rw [γ.sum_row x, hx]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => γ.nonneg x j)).mp h0 y (Finset.mem_univ y)

/-- Transportation cost of a coupling against a cost function. -/
def cost (γ : Coupling μ ν) (d : S → T → ℝ) : ℝ := ∑ x, ∑ y, γ.w x y * d x y

lemma cost_nonneg (γ : Coupling μ ν) {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) :
    0 ≤ γ.cost d :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) (hd x y)

lemma cost_le_bound (γ : Coupling μ ν) {d : S → T → ℝ} {B : ℝ} (hd : ∀ x y, d x y ≤ B) :
    γ.cost d ≤ B := by
  have h : γ.cost d ≤ ∑ x, ∑ y, γ.w x y * B := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hd x y) (γ.nonneg x y)
  calc γ.cost d ≤ ∑ x, ∑ y, γ.w x y * B := h
    _ = (∑ x, ∑ y, γ.w x y) * B := by simp_rw [← Finset.sum_mul]
    _ = B := by rw [γ.total_mass, one_mul]

private lemma glue_sum_z (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (x : S) (y : T) :
    ∑ z, γ₁.w x y * γ₂.w y z / ν.w y = γ₁.w x y := by
  by_cases hy : ν.w y = 0
  · simp [γ₁.eq_zero_of_col hy]
  · have hstep : ∑ z, γ₁.w x y * γ₂.w y z / ν.w y
        = γ₁.w x y * (∑ z, γ₂.w y z) / ν.w y := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hstep, γ₂.sum_row y, mul_div_assoc, div_self hy, mul_one]

private lemma glue_sum_x (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) (y : T) (z : U) :
    ∑ x, γ₁.w x y * γ₂.w y z / ν.w y = γ₂.w y z := by
  by_cases hy : ν.w y = 0
  · simp [γ₂.eq_zero_of_row hy]
  · have hstep : ∑ x, γ₁.w x y * γ₂.w y z / ν.w y
        = (∑ x, γ₁.w x y) * γ₂.w y z / ν.w y := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hstep, γ₁.sum_col y, mul_comm, mul_div_assoc, div_self hy, mul_one]

/-- The glued coupling: transport `μ → ν` by `γ₁` and then `ν → ρ` by `γ₂`,
disintegrating through the middle marginal. -/
noncomputable def glue (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ) : Coupling μ ρ where
  w := fun x z => ∑ y, γ₁.w x y * γ₂.w y z / ν.w y
  nonneg := fun x z => Finset.sum_nonneg fun y _ =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  sum_row := fun x => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_z γ₁ γ₂ x]
    exact γ₁.sum_row x
  sum_col := fun z => by
    rw [Finset.sum_comm]
    simp_rw [glue_sum_x γ₁ γ₂ (z := z)]
    exact γ₂.sum_col z

/-- Cost of the glued coupling obeys the triangle inequality. -/
lemma glue_cost_le (γ₁ : Coupling μ ν) (γ₂ : Coupling ν ρ)
    {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z) :
    (γ₁.glue γ₂).cost d₃ ≤ γ₁.cost d₁ + γ₂.cost d₂ := by
  have ht0 : ∀ (x : S) (y : T) (z : U), 0 ≤ γ₁.w x y * γ₂.w y z / ν.w y := fun x y z =>
    div_nonneg (mul_nonneg (γ₁.nonneg x y) (γ₂.nonneg y z)) (ν.nonneg y)
  have hexpand : (γ₁.glue γ₂).cost d₃
      = ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z := by
    unfold cost glue
    simp_rw [Finset.sum_mul]
  have hbound : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₃ x z
      ≤ ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (htri x y z) (ht0 x y z)
  have h1 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₁ x y = γ₁.cost d₁ := by
    unfold cost
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, glue_sum_z γ₁ γ₂ x y]
  have h2 : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z = γ₂.cost d₂ := by
    unfold cost
    calc ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z
        = ∑ z, ∑ x, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z := Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ x, γ₁.w x y * γ₂.w y z / ν.w y * d₂ y z :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ z, ∑ y, γ₂.w y z * d₂ y z := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, glue_sum_x γ₁ γ₂ y z]
      _ = ∑ y, ∑ z, γ₂.w y z * d₂ y z := Finset.sum_comm
  have hsplit : ∑ x, ∑ z, ∑ y, γ₁.w x y * γ₂.w y z / ν.w y * (d₁ x y + d₂ y z)
      = γ₁.cost d₁ + γ₂.cost d₂ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, h2]
  rw [hexpand]
  exact hbound.trans_eq hsplit

/-- Componentwise coupling of two one-step laws given a coupling of the
starting distributions and couplings of the kernels. -/
def mixBind {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T')
    (κ : ∀ x y, Coupling (K x) (L y)) : Coupling (α.bind K) (β.bind L) where
  w := fun s' t' => ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
  nonneg := fun s' t' => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (γ.nonneg x y) ((κ x y).nonneg s' t')
  sum_row := fun s' => by
    calc ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_row s']
      _ = ∑ x, α.w x * (K x).w s' := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, γ.sum_row x]
      _ = (α.bind K).w s' := rfl
  sum_col := fun t' => by
    calc ∑ s', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t'
        = ∑ x, ∑ s', ∑ y, γ.w x y * (κ x y).w s' t' := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ s', γ.w x y * (κ x y).w s' t' :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ y, γ.w x y * (L y).w t' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, (κ x y).sum_col t']
      _ = ∑ y, ∑ x, γ.w x y * (L y).w t' := Finset.sum_comm
      _ = ∑ y, β.w y * (L y).w t' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, γ.sum_col y]
      _ = (β.bind L).w t' := rfl

lemma mixBind_cost {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') (κ : ∀ x y, Coupling (K x) (L y))
    (d : S' → T' → ℝ) :
    (γ.mixBind K L κ).cost d = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
  unfold cost mixBind
  calc ∑ s', ∑ t', (∑ x, ∑ y, γ.w x y * (κ x y).w s' t') * d s' t'
      = ∑ s', ∑ t', ∑ x, ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := by
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ s', ∑ x, ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ t', ∑ y, γ.w x y * (κ x y).w s' t' * d s' t' := Finset.sum_comm
    _ = ∑ x, ∑ s', ∑ y, ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ s', ∑ t', γ.w x y * (κ x y).w s' t' * d s' t' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, γ.w x y * (κ x y).cost d := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        unfold cost
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [mul_assoc]

end Coupling

/-! ## The optimal transport cost -/

/-- The set of achievable transport costs between `μ` and `ν`. -/
def costSet (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : Set ℝ :=
  Set.range fun γ : Coupling μ ν => γ.cost d

lemma costSet_nonempty (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) :
    (costSet d μ ν).Nonempty := ⟨_, ⟨Coupling.prod μ ν, rfl⟩⟩

lemma costSet_bddBelow {d : S → T → ℝ} (hd : ∀ x y, 0 ≤ d x y) (μ : FinDist S) (ν : FinDist T) :
    BddBelow (costSet d μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

/-- Optimal transport cost between two finite distributions for cost `d`:
the infimum of `γ.cost d` over all couplings `γ`.  For `d = ham` this is the
`W_Ham` of the paper. -/
noncomputable def W (d : S → T → ℝ) (μ : FinDist S) (ν : FinDist T) : ℝ :=
  sInf (costSet d μ ν)

section Wlemmas

variable {d : S → T → ℝ} {μ : FinDist S} {ν : FinDist T}

lemma W_le_cost (hd : ∀ x y, 0 ≤ d x y) (γ : Coupling μ ν) :
    W d μ ν ≤ γ.cost d :=
  csInf_le (costSet_bddBelow hd μ ν) ⟨γ, rfl⟩

lemma W_nonneg (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact γ.cost_nonneg hd

lemma le_W {c : ℝ} (h : ∀ γ : Coupling μ ν, c ≤ γ.cost d) : c ≤ W d μ ν := by
  refine le_csInf (costSet_nonempty d μ ν) ?_
  rintro r ⟨γ, rfl⟩
  exact h γ

lemma W_le_bound {B : ℝ} (hd : ∀ x y, 0 ≤ d x y) (hB : ∀ x y, d x y ≤ B) :
    W d μ ν ≤ B :=
  (W_le_cost hd (Coupling.prod μ ν)).trans ((Coupling.prod μ ν).cost_le_bound hB)

/-- Near-optimal couplings exist. -/
lemma exists_coupling_lt (_hd : ∀ x y, 0 ≤ d x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Coupling μ ν, γ.cost d < W d μ ν + ε := by
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (costSet_nonempty d μ ν)
    (lt_add_of_pos_right (W d μ ν) hε)
  obtain ⟨γ, rfl⟩ := hr
  exact ⟨γ, hlt⟩

end Wlemmas

/-- The transport cost from a distribution to itself vanishes (for a cost
vanishing on the diagonal). -/
lemma W_self [DecidableEq S] {d : S → S → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (hd0 : ∀ x, d x x = 0) (μ : FinDist S) : W d μ μ = 0 := by
  refine le_antisymm ?_ (W_nonneg hd)
  have hcost : (Coupling.diag μ).cost d = 0 := by
    unfold Coupling.cost
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    show (if y = x then μ.w x else 0) * d x y = 0
    rcases eq_or_ne y x with h | h
    · subst h; rw [if_pos rfl, hd0, mul_zero]
    · rw [if_neg h, zero_mul]
  calc W d μ μ ≤ (Coupling.diag μ).cost d := W_le_cost hd _
    _ = 0 := hcost

/-- Triangle inequality for the optimal transport cost, via gluing. -/
lemma W_triangle {d₁ : S → T → ℝ} {d₂ : T → U → ℝ} {d₃ : S → U → ℝ}
    (hd₁ : ∀ x y, 0 ≤ d₁ x y) (hd₂ : ∀ x y, 0 ≤ d₂ x y) (hd₃ : ∀ x y, 0 ≤ d₃ x y)
    (htri : ∀ x y z, d₃ x z ≤ d₁ x y + d₂ y z)
    (μ : FinDist S) (ν : FinDist T) (ρ : FinDist U) :
    W d₃ μ ρ ≤ W d₁ μ ν + W d₂ ν ρ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨γ₁, h₁⟩ := exists_coupling_lt (μ := μ) (ν := ν) hd₁ (half_pos hε)
  obtain ⟨γ₂, h₂⟩ := exists_coupling_lt (μ := ν) (ν := ρ) hd₂ (half_pos hε)
  have hglue := γ₁.glue_cost_le γ₂ htri
  have hW := W_le_cost hd₃ (γ₁.glue γ₂)
  linarith

/-- Transport between two one-step laws is bounded by the coupled average of
the pointwise transports. -/
lemma W_bind_le {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    {α : FinDist S} {β : FinDist T} (γ : Coupling α β)
    (K : S → FinDist S') (L : T → FinDist T') :
    W d' (α.bind K) (β.bind L) ≤ ∑ x, ∑ y, γ.w x y * W d' (K x) (L y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hκ : ∀ x : S, ∀ y : T, ∃ κ : Coupling (K x) (L y),
      κ.cost d' < W d' (K x) (L y) + ε := fun x y => exists_coupling_lt hd' hε
  choose κ hκ using hκ
  have h1 : W d' (α.bind K) (β.bind L) ≤ (γ.mixBind K L κ).cost d' := W_le_cost hd' _
  rw [γ.mixBind_cost K L κ d'] at h1
  have h2 : ∑ x, ∑ y, γ.w x y * (κ x y).cost d'
      ≤ ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hκ x y).le (γ.nonneg x y)
  have h3 : ∑ x, ∑ y, γ.w x y * (W d' (K x) (L y) + ε)
      = (∑ x, ∑ y, γ.w x y * W d' (K x) (L y)) + ε := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [γ.total_mass, one_mul]
  linarith

/-- Averaged perturbation bound: same starting law, two kernels. -/
lemma W_bind_diag [DecidableEq S] {d' : S' → T' → ℝ} (hd' : ∀ x y, 0 ≤ d' x y)
    (α : FinDist S) (K : S → FinDist S') (L : S → FinDist T') :
    W d' (α.bind K) (α.bind L) ≤ ∑ x, α.w x * W d' (K x) (L x) := by
  refine (W_bind_le hd' (Coupling.diag α) K L).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∀ y, (Coupling.diag α).w x y * W d' (K x) (L y)
      = if y = x then α.w x * W d' (K x) (L y) else 0 := by
    intro y
    show (if y = x then α.w x else 0) * W d' (K x) (L y) = _
    rcases eq_or_ne y x with h | h
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x fun y => α.w x * W d' (K x) (L y)]
  simp

/-- A pointwise contraction estimate for a kernel lifts to arbitrary starting
distributions. -/
lemma W_bind_contract {d : S → S → ℝ} {d' : S' → S' → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd' : ∀ x y, 0 ≤ d' x y)
    {c : ℝ} (hc : 0 ≤ c) (K : S → FinDist S')
    (hK : ∀ x y, W d' (K x) (K y) ≤ c * d x y) (α β : FinDist S) :
    W d' (α.bind K) (β.bind K) ≤ c * W d α β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hεc : 0 < ε / (c + 1) := by positivity
  obtain ⟨γ, hγ⟩ := exists_coupling_lt (μ := α) (ν := β) hd hεc
  have h1 := W_bind_le hd' γ K K
  have h2 : ∑ x, ∑ y, γ.w x y * W d' (K x) (K y) ≤ ∑ x, ∑ y, γ.w x y * (c * d x y) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hK x y) (γ.nonneg x y)
  have h3 : ∑ x, ∑ y, γ.w x y * (c * d x y) = c * γ.cost d := by
    unfold Coupling.cost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h4 : c * γ.cost d ≤ c * (W d α β + ε / (c + 1)) :=
    mul_le_mul_of_nonneg_left hγ.le hc
  have h5 : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by linarith : (0:ℝ) < c + 1)]
    nlinarith
  nlinarith

/-! ## Stationary comparison (Lemma 5.1 of the paper) -/

/-- A distribution is stationary for a kernel if one step leaves it unchanged. -/
def IsStationary (K : S → FinDist S) (π : FinDist S) : Prop := π.bind K = π

/-- **Lemma 5.1 (Stationary comparison).**  If `P` contracts the transport
cost at rate `c < 1` from arbitrary starting laws, and `Q` is a one-step
perturbation of `P` of size `D`, then the stationary laws of `P` and `Q` are
within `D / (1 - c)`. -/
theorem stationary_comparison [DecidableEq S] {d : S → S → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (P Q : S → FinDist S) (πP πQ : FinDist S)
    (hπP : IsStationary P πP) (hπQ : IsStationary Q πQ)
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ α β : FinDist S, W d (α.bind P) (β.bind P) ≤ c * W d α β)
    {D : ℝ} (hD : ∀ x, W d (P x) (Q x) ≤ D) :
    W d πP πQ ≤ D / (1 - c) := by
  have key : W d πP πQ ≤ c * W d πP πQ + D := by
    have hstep : W d πP πQ = W d (πP.bind P) (πQ.bind Q) := by
      rw [hπP, hπQ]
    have htriW := W_triangle hd hd hd htri (πP.bind P) (πQ.bind P) (πQ.bind Q)
    have hleft : W d (πP.bind P) (πQ.bind P) ≤ c * W d πP πQ := hcontr πP πQ
    have hright : W d (πQ.bind P) (πQ.bind Q) ≤ D := by
      refine (W_bind_diag hd πQ P Q).trans ?_
      have hsum : ∑ x, πQ.w x * W d (P x) (Q x) ≤ ∑ x, πQ.w x * D :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (πQ.nonneg x)
      have htot : ∑ x, πQ.w x * D = D := by rw [← Finset.sum_mul, πQ.sum_one, one_mul]
      linarith
    linarith [hstep ▸ htriW]
  have h1c : (0:ℝ) < 1 - c := by linarith
  rw [le_div_iff₀ h1c]
  nlinarith

end FinDist

end PottsCI


end -- module ZeroFreeness.Coupling.Foundations.FinDist


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.PathCoupling ===== -/
section
set_option autoImplicit true


/-!
# Hamming distance, path coupling, and the total-variation bound

The Hamming metric on configuration spaces `V → C`, the path-coupling
argument (one-step contraction for adjacent configurations extends to
arbitrary pairs, and then to arbitrary starting distributions), and the
maximal-coupling bound `W ≤ B·‖μ − ν‖₁/2` used for the `x → 0` limit
(`EndpointContinuity`) and in CLMM Lemma 5.13 (`SphereCoupling`).
-/

namespace PottsCI

open Finset

variable {V : Type*} {C : Type*} [Fintype V] [DecidableEq C]

/-- Hamming distance between two configurations, as a natural number. -/
def hamCard (x y : V → C) : ℕ := (Finset.univ.filter fun u => x u ≠ y u).card

/-- Hamming distance as a real-valued cost function; this is the `Ham` of the
paper, and `FinDist.W ham` is the paper's `W_Ham`. -/
def ham (x y : V → C) : ℝ := hamCard x y

lemma ham_nonneg : ∀ x y : V → C, 0 ≤ ham x y := fun _ _ => Nat.cast_nonneg _

lemma hamCard_self (x : V → C) : hamCard x x = 0 := by simp [hamCard]

lemma ham_self (x : V → C) : ham x x = 0 := by simp [ham, hamCard_self]

lemma hamCard_comm (x y : V → C) : hamCard x y = hamCard y x := by
  unfold hamCard
  congr 1
  ext u
  simp [ne_comm]

lemma ham_comm (x y : V → C) : ham x y = ham y x := by
  unfold ham; rw [hamCard_comm]

lemma hamCard_eq_zero {x y : V → C} (h : hamCard x y = 0) : x = y := by
  funext u
  by_contra hne
  have hu : u ∈ Finset.univ.filter fun v => x v ≠ y v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hne
  rw [hamCard, Finset.card_eq_zero] at h
  rw [h] at hu
  exact absurd hu (Finset.notMem_empty u)

lemma hamCard_triangle [DecidableEq V] (x y z : V → C) :
    hamCard x z ≤ hamCard x y + hamCard y z := by
  unfold hamCard
  have hsub : (Finset.univ.filter fun u => x u ≠ z u)
      ⊆ (Finset.univ.filter fun u => x u ≠ y u) ∪ (Finset.univ.filter fun u => y u ≠ z u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    exact hu (hcon.1.trans hcon.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma ham_triangle [DecidableEq V] (x y z : V → C) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  exact_mod_cast hamCard_triangle x y z

lemma hamCard_le_card (x y : V → C) : hamCard x y ≤ Fintype.card V := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ]

lemma ham_le_card (x y : V → C) : ham x y ≤ Fintype.card V := by
  unfold ham
  exact_mod_cast hamCard_le_card x y

/-- Going one step along a Hamming geodesic: if `x` and `y` are at Hamming
distance `k+1`, there is `z` adjacent to `x` with `hamCard z y = k`. -/
lemma exists_intermediate [DecidableEq V] {x y : V → C} {k : ℕ} (h : hamCard x y = k + 1) :
    ∃ z : V → C, hamCard x z = 1 ∧ hamCard z y = k := by
  have hne : (Finset.univ.filter fun u => x u ≠ y u).Nonempty := by
    rw [← Finset.card_pos, ← hamCard, h]
    exact Nat.succ_pos k
  obtain ⟨u, hu⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨Function.update x u (y u), ?_, ?_⟩
  · have hset : (Finset.univ.filter fun v => x v ≠ Function.update x u (y u) v) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simpa using hu
      · simp [hv]
    rw [hamCard, hset, Finset.card_singleton]
  · have hset : (Finset.univ.filter fun v => Function.update x u (y u) v ≠ y v)
        = (Finset.univ.filter fun v => x v ≠ y v).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Function.update_apply]
      rcases eq_or_ne v u with rfl | hv
      · simp
      · simp [hv]
    rw [hamCard, hset, Finset.card_erase_of_mem (by simpa using hu), ← hamCard, h]
    omega

/-- **Path coupling, pointwise form.**  A one-step transport bound `c` for
adjacent configurations extends to `c · Ham(x,y)` for arbitrary pairs, by
composing couplings along a Hamming geodesic. -/
lemma W_ham_le_of_adjacent [DecidableEq V] [Fintype C]
    (K : (V → C) → FinDist (V → C)) {c : ℝ}
    (h1 : ∀ x y : V → C, hamCard x y = 1 → FinDist.W ham (K x) (K y) ≤ c) :
    ∀ x y : V → C, FinDist.W ham (K x) (K y) ≤ c * hamCard x y := by
  have main : ∀ k : ℕ, ∀ x y : V → C, hamCard x y = k →
      FinDist.W ham (K x) (K y) ≤ c * k := by
    intro k
    induction k with
    | zero =>
      intro x y hxy
      have hxy' : x = y := hamCard_eq_zero hxy
      subst hxy'
      rw [FinDist.W_self ham_nonneg ham_self]
      simp
    | succ k ih =>
      intro x y hxy
      obtain ⟨z, hz1, hzk⟩ := exists_intermediate hxy
      have htri := FinDist.W_triangle ham_nonneg ham_nonneg ham_nonneg ham_triangle
        (K x) (K z) (K y)
      have h2 := h1 x z hz1
      have h3 := ih z y hzk
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      calc FinDist.W ham (K x) (K y)
          ≤ FinDist.W ham (K x) (K z) + FinDist.W ham (K z) (K y) := htri
        _ ≤ c + c * k := add_le_add h2 h3
        _ = c * ((k : ℝ) + 1) := by ring
        _ = c * ((k + 1 : ℕ) : ℝ) := by rw [hcast]
  intro x y
  exact main (hamCard x y) x y rfl

/-- **Path coupling for measures**: adjacent one-step contraction lifts to
arbitrary starting distributions. -/
lemma W_ham_bind_contract [DecidableEq V] [Fintype C]
    (K : (V → C) → FinDist (V → C)) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ x y : V → C, hamCard x y = 1 → FinDist.W ham (K x) (K y) ≤ c)
    (α β : FinDist (V → C)) :
    FinDist.W ham (α.bind K) (β.bind K) ≤ c * FinDist.W ham α β := by
  refine FinDist.W_bind_contract ham_nonneg ham_nonneg hc K ?_ α β
  intro x y
  exact W_ham_le_of_adjacent K h1 x y

/-! ## The maximal-coupling (total variation) bound -/

/-- Transport cost is at most `B/2` times the `ℓ¹`-distance of the weight
functions, for any cost bounded by `B` and vanishing on the diagonal.  Proof by
the maximal coupling: couple the common mass `min μ ν` diagonally and the
residual masses independently. -/
lemma W_le_half_l1 {S : Type*} [Fintype S] [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0) (hB : ∀ x y, d x y ≤ B)
    (μ ν : FinDist S) :
    FinDist.W d μ ν ≤ B * (∑ x, |μ.w x - ν.w x|) / 2 := by
  classical
  set m : S → ℝ := fun x => min (μ.w x) (ν.w x) with hm
  set t : ℝ := ∑ x, (μ.w x - m x) with htdef
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min (μ.nonneg x) (ν.nonneg x)
  have hmμ : ∀ x, m x ≤ μ.w x := fun x => min_le_left _ _
  have hmν : ∀ x, m x ≤ ν.w x := fun x => min_le_right _ _
  have hμm0 : ∀ x, 0 ≤ μ.w x - m x := fun x => sub_nonneg.mpr (hmμ x)
  have hνm0 : ∀ x, 0 ≤ ν.w x - m x := fun x => sub_nonneg.mpr (hmν x)
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun x _ => hμm0 x
  -- `t` is also the total residual mass on the `ν` side
  have htν : t = ∑ x, (ν.w x - m x) := by
    rw [htdef, Finset.sum_sub_distrib, Finset.sum_sub_distrib, μ.sum_one, ν.sum_one]
  -- `∑ |μ - ν| = 2 t`
  have habs : ∀ x, |μ.w x - ν.w x| = (μ.w x - m x) + (ν.w x - m x) := by
    intro x
    rcases le_total (μ.w x) (ν.w x) with h | h
    · rw [abs_of_nonpos (by linarith)]
      simp only [hm]
      rw [min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith)]
      simp only [hm]
      rw [min_eq_right h]
      ring
  have hl1 : ∑ x, |μ.w x - ν.w x| = 2 * t := by
    calc ∑ x, |μ.w x - ν.w x| = ∑ x, ((μ.w x - m x) + (ν.w x - m x)) :=
          Finset.sum_congr rfl fun x _ => habs x
      _ = t + t := by rw [Finset.sum_add_distrib, ← htdef, ← htν]
      _ = 2 * t := by ring
  rcases eq_or_lt_of_le ht0 with ht | ht
  · -- no residual mass: `μ = ν`
    have hμν : μ = ν := by
      have hzero : ∀ x ∈ Finset.univ, μ.w x - m x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hμm0 x).mp (htdef.symm.trans ht.symm)
      have hzero' : ∀ x ∈ Finset.univ, ν.w x - m x = 0 := by
        have hn : (0:ℝ) = ∑ x, (ν.w x - m x) := ht.trans htν
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hνm0 x).mp hn.symm
      ext x
      have h1 := hzero x (Finset.mem_univ x)
      have h2 := hzero' x (Finset.mem_univ x)
      linarith
    subst hμν
    rw [FinDist.W_self hd hd0]
    have hz : ∑ x, |μ.w x - μ.w x| = 0 := by simp
    rw [hz]
    simp
  · -- positive residual mass: exhibit the maximal coupling
    have htne : t ≠ 0 := ne_of_gt ht
    have hγ0 : ∀ x y : S, 0 ≤ (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t := by
      intro x y
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
      split
      · exact hm0 x
      · exact le_rfl
    have hrow : ∀ x : S,
        ∑ y, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = μ.w x := by
      intro x
      rw [Finset.sum_add_distrib]
      have h1 : ∑ y : S, (if y = x then m x else 0) = m x := by simp
      have h2 : ∑ y : S, (μ.w x - m x) * (ν.w y - m y) / t = μ.w x - m x := by
        rw [← Finset.sum_div, ← Finset.mul_sum, ← htν, mul_div_assoc, div_self htne, mul_one]
      rw [h1, h2]
      ring
    have hcol : ∀ y : S,
        ∑ x, ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) = ν.w y := by
      intro y
      rw [Finset.sum_add_distrib]
      have h1 : ∑ x : S, (if y = x then m x else 0) = m y := by simp
      have h2 : ∑ x : S, (μ.w x - m x) * (ν.w y - m y) / t = ν.w y - m y := by
        rw [← Finset.sum_div, ← Finset.sum_mul, ← htdef, mul_comm, mul_div_assoc,
          div_self htne, mul_one]
      rw [h1, h2]
      ring
    set γ : FinDist.Coupling μ ν :=
      ⟨fun x y => (if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t,
        hγ0, hrow, hcol⟩ with hγdef
    have hcost : γ.cost d ≤ B * t := by
      have hterm : ∀ x y : S, γ.w x y * d x y
          = (if y = x then m x else 0) * d x y
            + (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
        intro x y
        show ((if y = x then m x else 0) + (μ.w x - m x) * (ν.w y - m y) / t) * d x y = _
        ring
      have hpart1 : ∑ x, ∑ y, (if y = x then m x else 0) * d x y = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rcases eq_or_ne y x with rfl | h
        · rw [if_pos rfl, hd0, mul_zero]
        · rw [if_neg h, zero_mul]
      have hpart2 : ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y ≤ B * t := by
        have hb : ∀ x y : S, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ (μ.w x - m x) * (ν.w y - m y) / t * B := fun x y =>
          mul_le_mul_of_nonneg_left (hB x y)
            (div_nonneg (mul_nonneg (hμm0 x) (hνm0 y)) ht0)
        calc ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y
            ≤ ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * B :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hb x y
          _ = (∑ x, (μ.w x - m x)) * (∑ y, (ν.w y - m y)) * t⁻¹ * B := by
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
              conv_rhs => rw [Finset.sum_mul]
          _ = t * t * t⁻¹ * B := by rw [← htdef, ← htν]
          _ = B * t := by field_simp
      calc γ.cost d = ∑ x, ∑ y, γ.w x y * d x y := rfl
        _ = ∑ x, ∑ y, ((if y = x then m x else 0) * d x y
              + (μ.w x - m x) * (ν.w y - m y) / t * d x y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
        _ = (∑ x, ∑ y, (if y = x then m x else 0) * d x y)
              + ∑ x, ∑ y, (μ.w x - m x) * (ν.w y - m y) / t * d x y := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 0 + B * t := add_le_add hpart1.le hpart2
        _ = B * t := by ring
    calc FinDist.W d μ ν ≤ γ.cost d := FinDist.W_le_cost hd γ
      _ ≤ B * t := hcost
      _ = B * (∑ x, |μ.w x - ν.w x|) / 2 := by rw [hl1]; ring

end PottsCI


end -- module ZeroFreeness.Coupling.Foundations.PathCoupling


/-! ===== transplanted module ZeroFreeness.Analysis.ComplexAverage ===== -/
section
set_option autoImplicit true


/-!
# Finite complex averages

This file develops the finite weighted-average estimates used in the
complex-average argument in `main.tex`, lines 720–800. Probabilities are
represented by real, nonnegative weights whose finite sum is one.
-/

namespace ZeroFreeness

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A finite complex average with real weights. -/
def complexAverage (p : ι → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * f i

/-- Finite nonnegative averaging does not increase a uniform norm bound. -/
theorem norm_complexAverage_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖complexAverage p f‖ ≤ B := by
  calc
    ‖complexAverage p f‖ ≤ ∑ i, ‖(p i : ℂ) * f i‖ := by
      exact norm_sum_le _ _
    _ = ∑ i, p i * ‖f i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
    _ ≤ ∑ i, p i * B := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Centering commutes with averaging when the weights have total mass one. -/
theorem complexAverage_sub_const (p : ι → ℝ) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => f i - a) = complexAverage p f - a := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp only [complexAverage, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hsumC, one_mul]

/-- Every convex combination of points in a closed disk remains in the disk. -/
theorem norm_complexAverage_sub_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (f : ι → ℂ) (a : ℂ) (B : ℝ)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : ‖complexAverage p f - a‖ ≤ B := by
  rw [← complexAverage_sub_const p hsum f a]
  exact norm_complexAverage_le p hp hsum _ B hf

/-- A disk centered at `a` of radius strictly below `‖a‖` excludes zero. -/
theorem complexAverage_ne_zero_of_norm_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (f : ι → ℂ) (a : ℂ) (B : ℝ) (hB : B < ‖a‖)
    (hf : ∀ i, ‖f i - a‖ ≤ B) : complexAverage p f ≠ 0 := by
  intro hz
  have hb := norm_complexAverage_sub_le p hp hsum f a B hf
  rw [hz, zero_sub, norm_neg] at hb
  exact (not_le_of_gt hB) hb

/-- A convenient rational exponential bound for the analytic estimates. -/
theorem exp_quarter_le_four_thirds : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos (1 / 4 : ℝ)
  have hm := mul_le_mul_of_nonneg_right h hp.le
  rw [inv_mul_cancel₀ (ne_of_gt hp)] at hm
  nlinarith

/-- The exponential is `4/3`-Lipschitz on the quarter disk. -/
theorem norm_exp_sub_exp_le_four_thirds (u v : ℂ)
    (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖Complex.exp u - Complex.exp v‖ ≤ (4 / 3 : ℝ) * ‖u - v‖ := by
  have bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4 : ℝ),
      ‖Complex.exp z‖ ≤ (4 / 3 : ℝ) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz')).trans
      exp_quarter_le_four_thirds
  exact (convex_closedBall (0 : ℂ) (1 / 4 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) bound
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)

/-- Exponents in the quarter disk give values in the third disk about one. -/
theorem norm_exp_sub_one_le_third (u : ℂ) (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.exp u - 1‖ ≤ (1 / 3 : ℝ) := by
  have h := norm_exp_sub_exp_le_four_thirds u 0 hu (by norm_num)
  simp only [Complex.exp_zero, sub_zero] at h
  linarith

/-- The averaged exponential remains in the third disk about one. -/
theorem norm_complexAverage_exp_sub_one_le (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    ‖complexAverage p (fun i => Complex.exp (u i)) - 1‖ ≤ (1 / 3 : ℝ) := by
  exact norm_complexAverage_sub_le p hp hsum _ 1 _
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

/-- In particular the averaged exponential cannot vanish. -/
theorem complexAverage_exp_ne_zero (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) :
    complexAverage p (fun i => Complex.exp (u i)) ≠ 0 := by
  exact complexAverage_ne_zero_of_norm_sub_le p hp hsum _ 1 (1 / 3) (by norm_num)
    (fun i => norm_exp_sub_one_le_third (u i) (hu i))

/-- The third disk about one lies in the domain of the principal logarithm. -/
theorem mem_slitPlane_of_norm_sub_one_le_third (z : ℂ)
    (hz : ‖z - 1‖ ≤ (1 / 3 : ℝ)) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

/-- The logarithm is `3/2`-Lipschitz on the third disk about one. -/
theorem norm_log_sub_log_le_three_halves (u v : ℂ)
    (hu : ‖u - 1‖ ≤ (1 / 3 : ℝ)) (hv : ‖v - 1‖ ≤ (1 / 3 : ℝ)) :
    ‖Complex.log u - Complex.log v‖ ≤ (3 / 2 : ℝ) * ‖u - v‖ := by
  have hnorm : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z - 1‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have bound : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3 : ℝ),
      ‖z⁻¹‖ ≤ (3 / 2 : ℝ) := by
    intro z hz
    have hn := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at hn
    have hz' := hnorm z hz
    have hlow : (2 / 3 : ℝ) ≤ ‖z‖ := by linarith
    rw [norm_inv]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hlow
    norm_num at hi ⊢
    exact hi
  exact (convex_closedBall (1 : ℂ) (1 / 3 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (Complex.hasDerivAt_log
      (mem_slitPlane_of_norm_sub_one_le_third z (hnorm z hz))).hasDerivWithinAt) bound
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)

/-- Comparing finite averages on one common coupling space. -/
theorem norm_complexAverage_sub_le_sum (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (f g : ι → ℂ) :
    ‖complexAverage p f - complexAverage p g‖ ≤ ∑ i, p i * ‖f i - g i‖ := by
  calc
    ‖complexAverage p f - complexAverage p g‖ =
        ‖∑ i, (p i : ℂ) * (f i - g i)‖ := by
      simp [complexAverage, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, ‖(p i : ℂ) * (f i - g i)‖ := norm_sum_le _ _
    _ = ∑ i, p i * ‖f i - g i‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]

/-- The complex-average comparison with its sharp-for-this-argument factor `2`.

The two exponent functions live on one common finite probability space. This
is exactly the form needed after choosing a coupling of the original laws.
The logarithms here are evaluated in the third disk about one, which avoids
the branch cut. Their difference is an explicit logarithm of the quotient.
-/
theorem norm_log_complexAverage_exp_sub_le (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) (hv : ∀ i, ‖v i‖ ≤ 1 / 4) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (u i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (v i)))‖ ≤
      2 * ∑ i, p i * ‖u i - v i‖ := by
  have hav := norm_complexAverage_sub_le_sum p hp
    (fun i => Complex.exp (u i)) (fun i => Complex.exp (v i))
  have hsumExp : (∑ i, p i * ‖Complex.exp (u i) - Complex.exp (v i)‖) ≤
      (4 / 3 : ℝ) * ∑ i, p i * ‖u i - v i‖ := by
    calc
      _ ≤ ∑ i, p i * ((4 / 3 : ℝ) * ‖u i - v i‖) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (norm_exp_sub_exp_le_four_thirds (u i) (v i) (hu i) (hv i)) (hp i)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hlog := norm_log_sub_log_le_three_halves
    (complexAverage p (fun i => Complex.exp (u i)))
    (complexAverage p (fun i => Complex.exp (v i)))
    (norm_complexAverage_exp_sub_one_le p hp hsum u hu)
    (norm_complexAverage_exp_sub_one_le p hp hsum v hv)
  linarith

/-- The explicit logarithmic difference exponentiates to the quotient. -/
theorem exp_log_complexAverage_exp_sub (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1 / 4) (hv : ∀ i, ‖v i‖ ≤ 1 / 4) :
    Complex.exp (Complex.log (complexAverage p (fun i => Complex.exp (u i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (v i)))) =
      complexAverage p (fun i => Complex.exp (u i)) /
        complexAverage p (fun i => Complex.exp (v i)) := by
  rw [Complex.exp_sub, Complex.exp_log (complexAverage_exp_ne_zero p hp hsum u hu),
    Complex.exp_log (complexAverage_exp_ne_zero p hp hsum v hv)]

/-- Adding a common exponent factors out of the finite average. -/
theorem complexAverage_exp_add_const (p : ι → ℝ) (u : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => Complex.exp (u i + a)) =
      Complex.exp a * complexAverage p (fun i => Complex.exp (u i)) := by
  simp only [complexAverage, Complex.exp_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Centering both exponent functions by the same constant preserves their quotient. -/
theorem complexAverage_exp_centered_quotient (p : ι → ℝ) (u v : ι → ℂ) (a : ℂ) :
    complexAverage p (fun i => Complex.exp (u i)) /
      complexAverage p (fun i => Complex.exp (v i)) =
    complexAverage p (fun i => Complex.exp (u i - a)) /
      complexAverage p (fun i => Complex.exp (v i - a)) := by
  have hu := complexAverage_exp_add_const p (fun i => u i - a) a
  have hv := complexAverage_exp_add_const p (fun i => v i - a) a
  simp only [sub_add_cancel] at hu hv
  rw [hu, hv, mul_div_mul_left _ _ (Complex.exp_ne_zero a)]

/-- The `2 A · cost + 4 δ` comparison on a common finite coupling space.

Here `h₀` and `h₁` are the two evaluations of the centered common response,
and `d` is their pointwise coupling distance. Marginal identities can then
rewrite these two averages as the original expectations under two laws.
-/
theorem complex_average_comparison (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (h₀ h₁ η₀ η₁ : ι → ℂ) (d : ι → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ i, ‖h₀ i‖ ≤ 1 / 8) (hh₁ : ∀ i, ‖h₁ i‖ ≤ 1 / 8)
    (hη₀ : ∀ i, ‖η₀ i‖ ≤ δ) (hη₁ : ∀ i, ‖η₁ i‖ ≤ δ)
    (hlip : ∀ i, ‖h₀ i - h₁ i‖ ≤ A * d i) :
    ‖Complex.log (complexAverage p (fun i => Complex.exp (h₀ i + η₀ i))) -
      Complex.log (complexAverage p (fun i => Complex.exp (h₁ i + η₁ i)))‖ ≤
      2 * A * (∑ i, p i * d i) + 4 * δ := by
  have hu : ∀ i, ‖h₀ i + η₀ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₀ i) (η₀ i)
    have hh := hh₀ i
    have he := hη₀ i
    linarith
  have hv : ∀ i, ‖h₁ i + η₁ i‖ ≤ 1 / 4 := by
    intro i
    have h := norm_add_le (h₁ i) (η₁ i)
    have hh := hh₁ i
    have he := hη₁ i
    linarith
  have hdiff : ∀ i, ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖ ≤ A * d i + 2 * δ := by
    intro i
    have heq : h₀ i + η₀ i - (h₁ i + η₁ i) =
        (h₀ i - h₁ i) + (η₀ i - η₁ i) := by ring
    rw [heq]
    have h := norm_add_le (h₀ i - h₁ i) (η₀ i - η₁ i)
    have he := norm_sub_le (η₀ i) (η₁ i)
    have hl := hlip i
    have h0 := hη₀ i
    have h1 := hη₁ i
    linarith
  have hsumDiff : (∑ i, p i * ‖h₀ i + η₀ i - (h₁ i + η₁ i)‖) ≤
      A * (∑ i, p i * d i) + 2 * δ := by
    calc
      _ ≤ ∑ i, p i * (A * d i + 2 * δ) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiff i) (hp i)
      _ = A * (∑ i, p i * d i) + 2 * δ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hsum, one_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have h := norm_log_complexAverage_exp_sub_le p hp hsum
    (fun i => h₀ i + η₀ i) (fun i => h₁ i + η₁ i) hu hv
  linarith

/-- Parameter-dependent averaged exponentials have a differentiable logarithm
on every domain where the centered exponents stay in the quarter disk.

This supplies the branch needed to compare with a logarithm continued from
a base point; it is stronger than a merely pointwise choice of a logarithm.
-/
theorem differentiableOn_log_complexAverage_exp (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (u : ι → ℂ → ℂ) (s : Set ℂ)
    (hu : ∀ i, DifferentiableOn ℂ (u i) s)
    (hbound : ∀ z ∈ s, ∀ i, ‖u i z‖ ≤ 1 / 4) :
    DifferentiableOn ℂ
      (fun z => Complex.log (complexAverage p (fun i => Complex.exp (u i z)))) s := by
  apply DifferentiableOn.clog
  · unfold complexAverage
    exact DifferentiableOn.fun_sum fun i _ => (hu i).cexp.const_mul (p i : ℂ)
  · intro z hz
    exact mem_slitPlane_of_norm_sub_one_le_third _
      (norm_complexAverage_exp_sub_one_le p hp hsum _ (hbound z hz))

/-- The chosen logarithm is normalized at any base point with zero exponents. -/
theorem log_complexAverage_exp_zero (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    Complex.log (complexAverage p (fun _ => Complex.exp (0 : ℂ))) = 0 := by
  have hsumC : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hsum
  simp [complexAverage, hsumC]

end

end ZeroFreeness


end -- module ZeroFreeness.Analysis.ComplexAverage


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.FiniteCoupling ===== -/
section
set_option autoImplicit true


/-!
# Finite coupling interfaces for the zero-free argument

The finite transport foundations are reused from `PottsCI.FinDist`. This file
connects their coupling matrices to expectations of real and complex
observables. It also records the averaging argument which selects a shell
of low expected disagreement cost.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S T : Type*} [Fintype S] [Fintype T]
variable {μ : FinDist S} {ν : FinDist T}

/-- Finite expectation of a real observable. -/
def expectReal (μ : FinDist S) (f : S → ℝ) : ℝ := ∑ x, μ.w x * f x

/-- Finite expectation of a complex observable. -/
def expectComplex (μ : FinDist S) (f : S → ℂ) : ℂ := ∑ x, (μ.w x : ℂ) * f x

@[simp] theorem expectReal_const (μ : FinDist S) (c : ℝ) :
    expectReal μ (fun _ => c) = c := by
  simp only [expectReal, ← Finset.sum_mul, μ.sum_one, one_mul]

@[simp] theorem expectComplex_const (μ : FinDist S) (c : ℂ) :
    expectComplex μ (fun _ => c) = c := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, μ.sum_one,
    Complex.ofReal_one, one_mul]

theorem expectReal_mono (μ : FinDist S) {f g : S → ℝ}
    (h : ∀ x, f x ≤ g x) : expectReal μ f ≤ expectReal μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem coupling_real_left (π : Coupling μ ν) (f : S → ℝ) :
    (∑ x, ∑ y, π.w x y * f x) = expectReal μ f := by
  simp only [expectReal, ← Finset.sum_mul, π.sum_row]

theorem coupling_real_right (π : Coupling μ ν) (g : T → ℝ) :
    (∑ x, ∑ y, π.w x y * g y) = expectReal ν g := by
  rw [Finset.sum_comm]
  simp only [expectReal, ← Finset.sum_mul, π.sum_col]

theorem coupling_complex_left (π : Coupling μ ν) (f : S → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * f x) = expectComplex μ f := by
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_row]

theorem coupling_complex_right (π : Coupling μ ν) (g : T → ℂ) :
    (∑ x, ∑ y, (π.w x y : ℂ) * g y) = expectComplex ν g := by
  rw [Finset.sum_comm]
  simp only [expectComplex, ← Finset.sum_mul, ← Complex.ofReal_sum, π.sum_col]

theorem expectComplex_sub_eq_coupling (π : Coupling μ ν)
    (f : S → ℂ) (g : T → ℂ) :
    expectComplex μ f - expectComplex ν g =
      ∑ x, ∑ y, (π.w x y : ℂ) * (f x - g y) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [coupling_complex_left, coupling_complex_right]

/-- A coupling matrix regarded as a probability law on the product type. -/
def couplingLaw (π : Coupling μ ν) : FinDist (S × T) where
  w p := π.w p.1 p.2
  nonneg p := π.nonneg p.1 p.2
  sum_one := by
    rw [Fintype.sum_prod_type]
    exact π.total_mass

theorem expectComplex_couplingLaw_left (π : Coupling μ ν) (f : S → ℂ) :
    expectComplex (couplingLaw π) (fun p => f p.1) = expectComplex μ f := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_left π f

theorem expectComplex_couplingLaw_right (π : Coupling μ ν) (g : T → ℂ) :
    expectComplex (couplingLaw π) (fun p => g p.2) = expectComplex ν g := by
  simp only [expectComplex, couplingLaw, Fintype.sum_prod_type]
  exact coupling_complex_right π g

theorem expectReal_couplingLaw_cost (π : Coupling μ ν) (d : S → T → ℝ) :
    expectReal (couplingLaw π) (fun p => d p.1 p.2) = π.cost d := by
  simp only [expectReal, couplingLaw, Fintype.sum_prod_type, Coupling.cost]

/-- The expectation difference is bounded by the expected pointwise norm
difference under any coupling. -/
theorem norm_expectComplex_sub_le_cost (π : Coupling μ ν)
    (f : S → ℂ) (g : T → ℂ) :
    ‖expectComplex μ f - expectComplex ν g‖ ≤
      π.cost (fun x y => ‖f x - g y‖) := by
  rw [expectComplex_sub_eq_coupling π]
  calc
    ‖∑ x, ∑ y, (π.w x y : ℂ) * (f x - g y)‖ ≤
        ∑ x, ‖∑ y, (π.w x y : ℂ) * (f x - g y)‖ := norm_sum_le _ _
    _ ≤ ∑ x, ∑ y, ‖(π.w x y : ℂ) * (f x - g y)‖ := by
      exact Finset.sum_le_sum fun x _ => norm_sum_le _ _
    _ = π.cost (fun x y => ‖f x - g y‖) := by
      unfold Coupling.cost
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (π.nonneg x y)]

theorem cost_le_cost (π : Coupling μ ν) {d e : S → T → ℝ}
    (h : ∀ x y, d x y ≤ e x y) : π.cost d ≤ π.cost e :=
  Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (π.nonneg x y)

theorem cost_mul_left (π : Coupling μ ν) (L : ℝ) (d : S → T → ℝ) :
    π.cost (fun x y => L * d x y) = L * π.cost d := by
  simp only [Coupling.cost, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem norm_expectComplex_sub_le_cost_of_lipschitz (π : Coupling μ ν)
    (f : S → ℂ) (g : T → ℂ) (L : ℝ) (d : S → T → ℝ)
    (hfg : ∀ x y, ‖f x - g y‖ ≤ L * d x y) :
    ‖expectComplex μ f - expectComplex ν g‖ ≤ L * π.cost d := by
  calc
    ‖expectComplex μ f - expectComplex ν g‖ ≤
        π.cost (fun x y => ‖f x - g y‖) := norm_expectComplex_sub_le_cost π f g
    _ ≤ π.cost (fun x y => L * d x y) := cost_le_cost π hfg
    _ = L * π.cost d := cost_mul_left π L d

/-- The complex-observable transport bound uses the defining infimum of `W`;
it does not assume the existence of an optimal coupling. -/
theorem norm_expectComplex_sub_le_W_of_lipschitz
    (f : S → ℂ) (g : T → ℂ) {L : ℝ} (hL : 0 ≤ L) (d : S → T → ℝ)
    (hfg : ∀ x y, ‖f x - g y‖ ≤ L * d x y) :
    ‖expectComplex μ f - expectComplex ν g‖ ≤ L * W d μ ν := by
  rcases eq_or_lt_of_le hL with hL | hL
  · have h := norm_expectComplex_sub_le_cost_of_lipschitz (Coupling.prod μ ν) f g L d hfg
    simpa [← hL] using h
  · have hW : ‖expectComplex μ f - expectComplex ν g‖ / L ≤ W d μ ν := by
      apply le_W
      intro π
      apply (div_le_iff₀ hL).2
      simpa [mul_comm] using norm_expectComplex_sub_le_cost_of_lipschitz π f g L d hfg
    exact (div_le_iff₀ hL).1 hW |>.trans_eq (mul_comm _ _)

/-- Sum of the expected shell costs equals the expected sum of shell costs. -/
theorem sum_cost_eq_cost_sum {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) :
    (∑ i, π.cost (d i)) = π.cost (fun x y => ∑ i, d i x y) := by
  unfold Coupling.cost
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ x, ∑ y, π.w x y * d i x y) =
        ∑ x, ∑ i, ∑ y, π.w x y * d i x y := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, π.w x y * d i x y := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem sum_cost_le_cost {ι : Type*} [Fintype ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, π.cost (d i)) ≤ π.cost D := by
  rw [sum_cost_eq_cost_sum]
  exact cost_le_cost π h

/-- If disjoint shell costs have total expected cost at most `B`, some shell
has expected cost at most `B / number_of_shells`. -/
theorem exists_low_cost_shell {ι : Type*} [Fintype ι] [Nonempty ι]
    (π : Coupling μ ν) (d : ι → S → T → ℝ) {B : ℝ}
    (hbudget : (∑ i, π.cost (d i)) ≤ B) :
    ∃ i, π.cost (d i) ≤ B / Fintype.card ι := by
  classical
  by_contra h
  push Not at h
  have hsum : ∑ i : ι, B / (Fintype.card ι : ℝ) < ∑ i, π.cost (d i) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (∑ _ : ι, B / (Fintype.card ι : ℝ)) = B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

/-- A family of nonnegative shell costs dominated by a total cost is also
dominated after taking optimal transport costs. The same coupling may be used
to bound every shell, before taking the infimum for the total cost. -/
theorem sum_W_le_W {ι : Type*} [Fintype ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) :
    (∑ i, W (d i) μ ν) ≤ W D μ ν := by
  apply le_W
  intro π
  calc
    (∑ i, W (d i) μ ν) ≤ ∑ i, π.cost (d i) :=
      Finset.sum_le_sum fun i _ => W_le_cost (hd i) π
    _ ≤ π.cost D := sum_cost_le_cost π d D h

/-- A total CI budget selects a low-cost shell directly at the transport
level. No minimizing coupling or limiting choice of a shell is assumed. -/
theorem exists_low_W_shell {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → S → T → ℝ) (D : S → T → ℝ)
    (hd : ∀ i x y, 0 ≤ d i x y)
    (h : ∀ x y, ∑ i, d i x y ≤ D x y) {B : ℝ}
    (hbudget : W D μ ν ≤ B) :
    ∃ i, W (d i) μ ν ≤ B / Fintype.card ι := by
  classical
  have htotal : (∑ i, W (d i) μ ν) ≤ B := (sum_W_le_W d D hd h).trans hbudget
  by_contra hnone
  push Not at hnone
  have hsum : ∑ i : ι, B / (Fintype.card ι : ℝ) < ∑ i, W (d i) μ ν := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hnone i)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : (∑ _ : ι, B / (Fintype.card ι : ℝ)) = B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  linarith

/-- The complex-average comparison rewritten in terms of its two marginal
laws and the cost of their coupling. -/
theorem complex_average_comparison_coupling (π : Coupling μ ν)
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) (A δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * π.cost d + 4 * δ := by
  have hcomp := complex_average_comparison (couplingLaw π).w
    (couplingLaw π).nonneg (couplingLaw π).sum_one
    (fun p => h₀ p.1) (fun p => h₁ p.2)
    (fun p => η₀ p.1) (fun p => η₁ p.2)
    (fun p => d p.1 p.2) A δ hδ
    (fun p => hh₀ p.1) (fun p => hh₁ p.2)
    (fun p => hη₀ p.1) (fun p => hη₁ p.2)
    (fun p => hlip p.1 p.2)
  change ‖Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₀ p.1 + η₀ p.1))) -
      Complex.log (expectComplex (couplingLaw π) (fun p => Complex.exp (h₁ p.2 + η₁ p.2)))‖ ≤
      2 * A * expectReal (couplingLaw π) (fun p => d p.1 p.2) + 4 * δ at hcomp
  rw [expectComplex_couplingLaw_left π (fun x => Complex.exp (h₀ x + η₀ x)),
    expectComplex_couplingLaw_right π (fun y => Complex.exp (h₁ y + η₁ y)),
    expectReal_couplingLaw_cost π d] at hcomp
  exact hcomp

/-- The marginal complex-average comparison with optimal transport cost.
The infimum argument also covers `A = 0`. -/
theorem complex_average_comparison_W
    (h₀ η₀ : S → ℂ) (h₁ η₁ : T → ℂ) (d : S → T → ℝ) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ)
    (hδ : δ ≤ 1 / 8)
    (hh₀ : ∀ x, ‖h₀ x‖ ≤ 1 / 8) (hh₁ : ∀ y, ‖h₁ y‖ ≤ 1 / 8)
    (hη₀ : ∀ x, ‖η₀ x‖ ≤ δ) (hη₁ : ∀ y, ‖η₁ y‖ ≤ δ)
    (hlip : ∀ x y, ‖h₀ x - h₁ y‖ ≤ A * d x y) :
    ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖ ≤
      2 * A * W d μ ν + 4 * δ := by
  let C := ‖Complex.log (expectComplex μ (fun x => Complex.exp (h₀ x + η₀ x))) -
      Complex.log (expectComplex ν (fun y => Complex.exp (h₁ y + η₁ y)))‖
  have hcost : ∀ π : Coupling μ ν, C ≤ 2 * A * π.cost d + 4 * δ := fun π =>
    complex_average_comparison_coupling π h₀ η₀ h₁ η₁ d A δ hδ hh₀ hh₁ hη₀ hη₁ hlip
  rcases eq_or_lt_of_le hA with hA | hA
  · simpa [← hA] using hcost (Coupling.prod μ ν)
  · have h2A : 0 < 2 * A := by positivity
    have hW : (C - 4 * δ) / (2 * A) ≤ W d μ ν := by
      apply le_W
      intro π
      apply (div_le_iff₀ h2A).2
      have hπ := hcost π
      nlinarith
    have h := (div_le_iff₀ h2A).1 hW
    change C ≤ _
    nlinarith

/-- A pushforward through a deterministic map, built from the existing
finite kernel operation. -/
def mapLaw (μ : FinDist S) (f : S → T) : FinDist T := by
  classical
  exact μ.bind (fun x => FinDist.pure (f x))

/-- Apply deterministic maps to the two coordinates of a coupling. -/
def mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') :
    Coupling (mapLaw μ f) (mapLaw ν g) := by
  classical
  exact π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))

theorem cost_mapCoupling {S' T' : Type*} [Fintype S'] [Fintype T']
    (π : Coupling μ ν) (f : S → S') (g : T → T') (d : S' → T' → ℝ) :
    (mapCoupling π f g).cost d = π.cost (fun x y => d (f x) (g y)) := by
  classical
  change (π.mixBind (fun x => FinDist.pure (f x)) (fun y => FinDist.pure (g y))
    (fun x y => Coupling.prod (FinDist.pure (f x)) (FinDist.pure (g y)))).cost d = _
  rw [Coupling.mixBind_cost]
  simp only [Coupling.cost, Coupling.prod, FinDist.pure]
  simp

/-- Projection cannot increase transport beyond the pulled-back cost. -/
theorem W_mapLaw_le {S' T' : Type*} [Fintype S'] [Fintype T']
    (f : S → S') (g : T → T') (d : S' → T' → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) :
    W d (mapLaw μ f) (mapLaw ν g) ≤ W (fun x y => d (f x) (g y)) μ ν := by
  apply le_W
  intro π
  calc
    W d (mapLaw μ f) (mapLaw ν g) ≤ (mapCoupling π f g).cost d := W_le_cost hd _
    _ = π.cost (fun x y => d (f x) (g y)) := cost_mapCoupling π f g d

section HammingShells

variable {V C ι : Type*} [Fintype V]
variable [DecidableEq C] [DecidableEq ι]

/-- Each vertex belongs to at most one shell. `none` labels vertices outside
the selected shell family. This represents disjoint graph-distance spheres
without imposing additional graph hypotheses on the averaging lemma. -/
def shellHam (shellOf : V → Option ι) (i : ι) (σ τ : V → C) : ℝ :=
  ∑ v, if shellOf v = some i then (if σ v = τ v then 0 else 1) else 0

theorem shellHam_nonneg (shellOf : V → Option ι) (i : ι) (σ τ : V → C) :
    0 ≤ shellHam shellOf i σ τ := by
  unfold shellHam
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> norm_num

theorem sum_shellHam_le_ham [Fintype ι] (shellOf : V → Option ι) (σ τ : V → C) :
    (∑ i, shellHam shellOf i σ τ) ≤ PottsCI.ham σ τ := by
  classical
  have hham : PottsCI.ham σ τ = ∑ v, if σ v = τ v then (0 : ℝ) else 1 := by
    unfold PottsCI.ham PottsCI.hamCard
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp_all
  rw [hham]
  unfold shellHam
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  cases shellOf v with
  | none =>
      simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
      split_ifs <;> norm_num
  | some i => simp

/-- Coupling independence gives one shell whose transport cost is reduced
by the number of shells. This is a full finite Hamming statement, rather
than a hypothesis about a preselected shell. -/
theorem exists_low_hamming_shell [Fintype C] [Fintype ι] [DecidableEq V] [Nonempty ι]
    (μ ν : FinDist (V → C)) (shellOf : V → Option ι) {B : ℝ}
    (hCI : W PottsCI.ham μ ν ≤ B) :
    ∃ i, W (shellHam shellOf i) μ ν ≤ B / Fintype.card ι := by
  exact exists_low_W_shell (μ := μ) (ν := ν) (shellHam shellOf) PottsCI.ham
    (shellHam_nonneg shellOf) (sum_shellHam_le_ham shellOf) hCI

end HammingShells

end

end ZeroFreeness


end -- module ZeroFreeness.Coupling.Foundations.FiniteCoupling


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.EndpointContinuity ===== -/
section
set_option autoImplicit true


/-!
# Endpoint continuity on finite state spaces

This file isolates the finite-state limiting argument used when a positive-
temperature coupling estimate is sent to the hard endpoint.  A family of
nonnegative, unnormalised weights that converges pointwise and whose limiting
partition sum is positive has normalized laws converging pointwise and in
`ℓ¹`.  For every bounded nonnegative transport cost, the corresponding
optimal transport cost then converges to zero.

All statements are formulated for an arbitrary filter.  Taking the filter to
be `𝓝 t₀` gives continuity at a real endpoint; taking a one-sided neighbourhood
filter gives the corresponding one-sided limit.
-/

namespace PottsCI

open Finset Filter Topology

variable {S : Type*} [Fintype S]

namespace FinDist

/-- Normalize nonnegative weights of strictly positive total mass to a finite
probability distribution. -/
noncomputable def normalizeWeights (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∑ x, w x) : FinDist S where
  w := fun x => w x / ∑ y, w y
  nonneg := fun x => div_nonneg (hw x) hZ.le
  sum_one := by
    rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

@[simp]
lemma normalizeWeights_apply (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hZ : 0 < ∑ x, w x) (x : S) :
    (normalizeWeights w hw hZ).w x = w x / ∑ y, w y := rfl

/-- Normalizing the weight function of an existing finite distribution does
not change the distribution. -/
lemma normalizeWeights_self (μ : FinDist S) :
    normalizeWeights μ.w μ.nonneg (by simp [μ.sum_one]) = μ := by
  ext x
  simp [normalizeWeights_apply, μ.sum_one]

/-- The `ℓ¹` distance between the mass functions of two finite
distributions. -/
def l1Distance (μ ν : FinDist S) : ℝ := ∑ x, |μ.w x - ν.w x|

lemma l1Distance_nonneg (μ ν : FinDist S) : 0 ≤ l1Distance μ ν :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp]
lemma l1Distance_self (μ : FinDist S) : l1Distance μ μ = 0 := by
  simp [l1Distance]

lemma l1Distance_comm (μ ν : FinDist S) : l1Distance μ ν = l1Distance ν μ := by
  unfold l1Distance
  refine Finset.sum_congr rfl fun x _ => ?_
  exact abs_sub_comm _ _

section FilterLimits

variable {α : Type*} {l : Filter α}

/-- On a finite state space, pointwise convergence of probability masses
implies convergence in `ℓ¹`. -/
theorem tendsto_l1Distance_of_pointwise (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance (μ a) μ₀) l (𝓝 0) := by
  have hpoint : ∀ x : S,
      Tendsto (fun a => |(μ a).w x - μ₀.w x|) l (𝓝 0) := by
    intro x
    have hconst : Tendsto (fun _ : α => μ₀.w x) l (𝓝 (μ₀.w x)) :=
      tendsto_const_nhds
    simpa using ((hμ x).sub hconst).abs
  have hsum := tendsto_finsetSum (Finset.univ : Finset S) fun x _ => hpoint x
  simpa [l1Distance] using hsum

/-- The left-handed version of `tendsto_l1Distance_of_pointwise`. -/
theorem tendsto_l1Distance_of_pointwise_left (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => l1Distance μ₀ (μ a)) l (𝓝 0) := by
  have hright := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have heq : (fun a => l1Distance μ₀ (μ a)) =
      (fun a => l1Distance (μ a) μ₀) := by
    funext a
    exact l1Distance_comm _ _
  rw [heq]
  exact hright

/-- Pointwise convergence of unnormalised weights implies pointwise
convergence of their normalized probability masses, provided the limiting
partition sum is positive. -/
theorem tendsto_normalizeWeights_apply (w : α → S → ℝ) (w₀ : S → ℝ)
    (hw : ∀ a x, 0 ≤ w a x) (hZ : ∀ a, 0 < ∑ x, w a x)
    (hw₀ : ∀ x, 0 ≤ w₀ x) (hZ₀ : 0 < ∑ x, w₀ x)
    (hlim : ∀ x, Tendsto (fun a => w a x) l (𝓝 (w₀ x))) (x : S) :
    Tendsto
      (fun a => (normalizeWeights (w a) (hw a) (hZ a)).w x)
      l
      (𝓝 ((normalizeWeights w₀ hw₀ hZ₀).w x)) := by
  have hsum : Tendsto (fun a => ∑ y, w a y) l (𝓝 (∑ y, w₀ y)) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset S) fun y _ => hlim y
  convert (hlim x).div hsum (ne_of_gt hZ₀) using 1 <;> rfl

/-- Pointwise convergence of unnormalised weights implies `ℓ¹` convergence of
the normalized finite distributions. -/
theorem tendsto_normalizeWeights_l1 (w : α → S → ℝ) (w₀ : S → ℝ)
    (hw : ∀ a x, 0 ≤ w a x) (hZ : ∀ a, 0 < ∑ x, w a x)
    (hw₀ : ∀ x, 0 ≤ w₀ x) (hZ₀ : 0 < ∑ x, w₀ x)
    (hlim : ∀ x, Tendsto (fun a => w a x) l (𝓝 (w₀ x))) :
    Tendsto
      (fun a => l1Distance (normalizeWeights (w a) (hw a) (hZ a))
        (normalizeWeights w₀ hw₀ hZ₀))
      l (𝓝 0) :=
  tendsto_l1Distance_of_pointwise _ _
    (tendsto_normalizeWeights_apply w w₀ hw hZ hw₀ hZ₀ hlim)

/-- Pointwise convergence of finite probability masses implies convergence in
every Wasserstein cost that is nonnegative, zero on the diagonal, and
uniformly bounded. -/
theorem tendsto_W_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d (μ a) μ₀) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance (μ a) μ₀ / 2) l (𝓝 0) := by
    simpa using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB (μ a) μ₀

/-- The left-handed counterpart of `tendsto_W_of_pointwise`: the endpoint law
may occur in the first marginal of the transport cost. -/
theorem tendsto_W_left_of_pointwise [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (μ : α → FinDist S) (μ₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x))) :
    Tendsto (fun a => W d μ₀ (μ a)) l (𝓝 0) := by
  have hl1 := tendsto_l1Distance_of_pointwise_left μ μ₀ hμ
  have hu : Tendsto (fun a => B * l1Distance μ₀ (μ a) / 2) l (𝓝 0) := by
    simpa using (hl1.const_mul B).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu ?_ ?_
  · exact Filter.Eventually.of_forall fun a => W_nonneg hd
  · exact Filter.Eventually.of_forall fun a =>
      W_le_half_l1 hd hd0 hB μ₀ (μ a)

/-- Normalized laws obtained from convergent finite weights converge in every
bounded Wasserstein cost.  This is the reusable endpoint-closure theorem. -/
theorem tendsto_normalizeWeights_W [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (w : α → S → ℝ) (w₀ : S → ℝ)
    (hw : ∀ a x, 0 ≤ w a x) (hZ : ∀ a, 0 < ∑ x, w a x)
    (hw₀ : ∀ x, 0 ≤ w₀ x) (hZ₀ : 0 < ∑ x, w₀ x)
    (hlim : ∀ x, Tendsto (fun a => w a x) l (𝓝 (w₀ x))) :
    Tendsto
      (fun a => W d (normalizeWeights (w a) (hw a) (hZ a))
        (normalizeWeights w₀ hw₀ hZ₀))
      l (𝓝 0) :=
  tendsto_W_of_pointwise hd hd0 hB _ _
    (tendsto_normalizeWeights_apply w w₀ hw hZ hw₀ hZ₀ hlim)

/-- A uniform finite-temperature transport bound survives a finite-state
endpoint limit.  This is the final closure step used for coupling
independence at a hard endpoint. -/
theorem W_le_of_pointwise_limits [DecidableEq S] [l.NeBot]
    {d : S → S → ℝ} {B C : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hB : ∀ x y, d x y ≤ B)
    (μ ν : α → FinDist S) (μ₀ ν₀ : FinDist S)
    (hμ : ∀ x, Tendsto (fun a => (μ a).w x) l (𝓝 (μ₀.w x)))
    (hν : ∀ x, Tendsto (fun a => (ν a).w x) l (𝓝 (ν₀.w x)))
    (hC : ∀ᶠ a in l, W d (μ a) (ν a) ≤ C) :
    W d μ₀ ν₀ ≤ C := by
  have hleft := tendsto_W_left_of_pointwise hd hd0 hB μ μ₀ hμ
  have hright := tendsto_W_of_pointwise hd hd0 hB ν ν₀ hν
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hleftSmall : ∀ᶠ a in l, W d μ₀ (μ a) < ε / 2 :=
    (tendsto_order.mp hleft).2 (ε / 2) (half_pos hε)
  have hrightSmall : ∀ᶠ a in l, W d (ν a) ν₀ < ε / 2 :=
    (tendsto_order.mp hright).2 (ε / 2) (half_pos hε)
  have hfinal : ∀ᶠ a in l, W d μ₀ ν₀ ≤ C + ε := by
    filter_upwards [hleftSmall, hC, hrightSmall] with a hLa hCa hRa
    have hfirst := W_triangle hd hd hd htri μ₀ (μ a) ν₀
    have hsecond := W_triangle hd hd hd htri (μ a) (ν a) ν₀
    linarith
  exact (Filter.Eventually.exists hfinal).choose_spec

end FilterLimits

/-! The following wrappers spell out the most common application: a real
parameter tends to an endpoint `t₀`. -/

/-- Continuity at a real parameter of each normalized probability mass. -/
theorem continuousAt_normalizeWeights_apply (w : ℝ → S → ℝ) (t₀ : ℝ)
    (hw : ∀ t x, 0 ≤ w t x) (hZ : ∀ t, 0 < ∑ x, w t x)
    (hcont : ∀ x, ContinuousAt (fun t => w t x) t₀) (x : S) :
    ContinuousAt
      (fun t => (normalizeWeights (w t) (hw t) (hZ t)).w x) t₀ :=
  tendsto_normalizeWeights_apply w (w t₀) hw hZ (hw t₀) (hZ t₀) hcont x

/-- Continuity at a real endpoint in `ℓ¹`. -/
theorem continuousAt_normalizeWeights_l1 (w : ℝ → S → ℝ) (t₀ : ℝ)
    (hw : ∀ t x, 0 ≤ w t x) (hZ : ∀ t, 0 < ∑ x, w t x)
    (hcont : ∀ x, ContinuousAt (fun t => w t x) t₀) :
    Tendsto
      (fun t => l1Distance (normalizeWeights (w t) (hw t) (hZ t))
        (normalizeWeights (w t₀) (hw t₀) (hZ t₀)))
      (𝓝 t₀) (𝓝 0) :=
  tendsto_normalizeWeights_l1 w (w t₀) hw hZ (hw t₀) (hZ t₀) hcont

/-- Continuity at a real endpoint in every bounded Wasserstein cost. -/
theorem continuousAt_normalizeWeights_W [DecidableEq S] {d : S → S → ℝ} {B : ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hd0 : ∀ x, d x x = 0)
    (hB : ∀ x y, d x y ≤ B) (w : ℝ → S → ℝ) (t₀ : ℝ)
    (hw : ∀ t x, 0 ≤ w t x) (hZ : ∀ t, 0 < ∑ x, w t x)
    (hcont : ∀ x, ContinuousAt (fun t => w t x) t₀) :
    Tendsto
      (fun t => W d (normalizeWeights (w t) (hw t) (hZ t))
        (normalizeWeights (w t₀) (hw t₀) (hZ t₀)))
      (𝓝 t₀) (𝓝 0) :=
  tendsto_normalizeWeights_W hd hd0 hB w (w t₀) hw hZ (hw t₀) (hZ t₀) hcont

end FinDist

end PottsCI


end -- module ZeroFreeness.Coupling.Foundations.EndpointContinuity


/-! ===== transplanted module ZeroFreeness.Holant.Coupling ===== -/
section
set_option autoImplicit true


/-!
# Finite comparison lemmas for the Holant recursive coupling

These are the finite probabilistic ingredients of the recursive endpoint
comparison.  In particular, the anti-monotone change of density is proved
by symmetrizing a finite double sum; it is not an assumed marginal-order
property.  The Boolean coupling and its transport estimate include the
zero-mass branches.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S : Type*} [Fintype S]

/-- Symmetrization of the difference between two weighted first moments. -/
theorem moment_cross_identity (a b h : S → ℝ) :
    2 * ((∑ x, a x * h x) * (∑ y, b y) -
      (∑ x, a x) * (∑ y, b y * h y)) =
      ∑ x, ∑ y, (h x - h y) * (a x * b y - b x * a y) := by
  have hswap : (∑ x, ∑ y, (h y - h x) * a x * b y) =
      ∑ x, ∑ y, (h x - h y) * a y * b x := by
    rw [Finset.sum_comm]
  have hexpand : (∑ x, ∑ y,
      (h x - h y) * (a x * b y - b x * a y)) =
      (∑ x, ∑ y, (h x - h y) * a x * b y) -
      (∑ x, ∑ y, (h x - h y) * a y * b x) := by
    simp only [← Finset.sum_sub_distrib]
    congr 1
    ext x
    congr 1
    ext y
    ring
  rw [hexpand, ← hswap]
  have hneg : (∑ x, ∑ y, (h y - h x) * a x * b y) =
      -(∑ x, ∑ y, (h x - h y) * a x * b y) := by
    simp only [← Finset.sum_neg_distrib]
    congr 1
    ext x
    congr 1
    ext y
    ring
  rw [hneg]
  have hfactor : (∑ x, ∑ y, (h x - h y) * a x * b y) =
      (∑ x, a x * h x) * (∑ y, b y) -
        (∑ x, a x) * (∑ y, b y * h y) := by
    have hp₁ : (∑ x, a x * h x) * (∑ y, b y) =
        ∑ x, ∑ y, a x * h x * b y := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    have hp₂ : (∑ x, a x) * (∑ y, b y * h y) =
        ∑ x, ∑ y, a x * (b y * h y) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [hp₁, hp₂]
    simp only [← Finset.sum_sub_distrib]
    congr 1
    ext x
    congr 1
    ext y
    ring
  rw [hfactor]
  ring

/-- An ordered likelihood ratio orders the normalized expectation.  The
cross-product formulation remains meaningful when some weights vanish. -/
theorem normalized_moment_le (a b h : S → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hZa : 0 < ∑ x, a x) (hZb : 0 < ∑ x, b x)
    (hcross : ∀ x y, 0 ≤ (h x - h y) * (a x * b y - b x * a y)) :
    expectReal (normalizeWeights b hb hZb) h ≤
      expectReal (normalizeWeights a ha hZa) h := by
  have hsum : 0 ≤ ∑ x, ∑ y,
      (h x - h y) * (a x * b y - b x * a y) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hcross x y
  rw [← moment_cross_identity] at hsum
  have hcross' : (∑ x, b x * h x) * (∑ x, a x) ≤
      (∑ x, a x * h x) * (∑ x, b x) := by nlinarith
  unfold expectReal
  simp only [normalizeWeights_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  exact (div_le_div_iff₀ hZb hZa).2 hcross'

/-- Chen--Gu's expected-degree comparison follows directly from adjacent
log-concavity, for every nonnegative exterior weight.  Thus global
correlations in the rest of the graph require no independence assumption. -/
theorem shifted_degree_expectation_le (f : Holant.Signature)
    (base : S → ℝ) (degree : S → ℕ) (hbase : ∀ x, 0 ≤ base x)
    (hZ : 0 < ∑ x, base x * f.value (degree x))
    (hZ' : 0 < ∑ x, base x * f.value (degree x + 1)) :
    expectReal
      (normalizeWeights (fun x => base x * f.value (degree x + 1))
        (fun x => mul_nonneg (hbase x) (f.nonneg _)) hZ')
      (fun x => (degree x : ℝ)) ≤
    expectReal
      (normalizeWeights (fun x => base x * f.value (degree x))
        (fun x => mul_nonneg (hbase x) (f.nonneg _)) hZ)
      (fun x => (degree x : ℝ)) := by
  apply normalized_moment_le
  intro x y
  have hcore : 0 ≤ ((degree x : ℝ) - degree y) *
      (f.value (degree x) * f.value (degree y + 1) -
        f.value (degree x + 1) * f.value (degree y)) := by
    rcases le_total (degree y) (degree x) with h | h
    · apply mul_nonneg
      · exact sub_nonneg.mpr (by exact_mod_cast h)
      · have hcross := f.ratio_cross_le h
        nlinarith
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (by exact_mod_cast h)
      · exact sub_nonpos.mpr (f.ratio_cross_le h)
  calc
    0 ≤ (base x * base y) * (((degree x : ℝ) - degree y) *
        (f.value (degree x) * f.value (degree y + 1) -
          f.value (degree x + 1) * f.value (degree y))) :=
      mul_nonneg (mul_nonneg (hbase x) (hbase y)) hcore
    _ = _ := by ring

/-- The marginal of the value `true` at one Boolean coordinate. -/
def oneMarginal {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (e : E) : ℝ :=
  ∑ σ, μ.w σ * if σ e then 1 else 0

/-- Expected selected degree is the sum of incident one-edge marginals. -/
theorem expected_degree_eq_sum_marginal {E : Type*} [Fintype E] [DecidableEq E]
    (μ : FinDist (E → Bool)) (I : Finset E) :
    expectReal μ (fun σ => ∑ e ∈ I, if σ e then 1 else 0) =
      ∑ e ∈ I, oneMarginal μ e := by
  unfold expectReal oneMarginal
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Comparing expected incident degrees provides an edge at which the
unshifted marginal dominates.  This is the edge-selection step in the
recursive coupling, without requiring all incident marginals to be ordered. -/
theorem exists_ordered_edge {E : Type*} [Fintype E] [DecidableEq E]
    (μ ν : FinDist (E → Bool)) (I : Finset E) (hI : I.Nonempty)
    (hdeg : expectReal ν (fun σ => ∑ e ∈ I, if σ e then 1 else 0) ≤
      expectReal μ (fun σ => ∑ e ∈ I, if σ e then 1 else 0)) :
    ∃ e ∈ I, oneMarginal ν e ≤ oneMarginal μ e := by
  simp only [expected_degree_eq_sum_marginal] at hdeg
  exact Finset.exists_le_of_sum_le hI hdeg

/-- A Bernoulli law, including both degenerate endpoints. -/
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- The monotone optimal coupling of Bernoulli laws with `q ≤ p`.
Only `00`, `11`, and `10` can have positive mass. -/
def bernoulliCoupling {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) :
    Coupling (bernoulli p (hq0.trans hqp) hp1)
      (bernoulli q hq0 (hqp.trans hp1)) where
  w a b := if a then (if b then q else p - q) else (if b then 0 else 1 - p)
  nonneg a b := by cases a <;> cases b <;> simp <;> linarith
  sum_row a := by cases a <;> simp [bernoulli]
  sum_col b := by cases b <;> simp [bernoulli]

/-- The recursive coupling's exact three-branch transport bound. -/
theorem three_branch_W_le {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    {d : S → S → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    (K L : Bool → FinDist S) :
    W d ((bernoulli p (hq0.trans hqp) hp1).bind K)
        ((bernoulli q hq0 (hqp.trans hp1)).bind L) ≤
      (1 - p) * W d (K false) (L false) + q * W d (K true) (L true) +
        (p - q) * W d (K true) (L false) := by
  have h := W_bind_le hd (bernoulliCoupling hq0 hqp hp1) K L
  simpa [Fintype.sum_bool, bernoulliCoupling, add_comm, add_left_comm,
    add_assoc] using h

/-- The strengthened one-step induction used to avoid stopping-time
formalization.  `z = (1-p)z₀` is the probability of the all-zero incident
configuration; the `00` branch retains that probability. -/
theorem recursive_cost_step {p q P z z₀ c₀ c₁ c₁₀ : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    (hz : z = (1 - p) * z₀)
    (hc₀ : c₀ ≤ P * (1 - z₀)) (hc₁ : c₁ ≤ P - 1)
    (hc₁₀ : c₁₀ ≤ 1 + (P - 1)) :
    (1 - p) * c₀ + q * c₁ + (p - q) * c₁₀ ≤ P * (1 - z) := by
  have h₀ := mul_le_mul_of_nonneg_left hc₀ (sub_nonneg.mpr hp1)
  have h₁ := mul_le_mul_of_nonneg_left hc₁ hq0
  have h₁₀ := mul_le_mul_of_nonneg_left hc₁₀ (sub_nonneg.mpr hqp)
  calc
    (1 - p) * c₀ + q * c₁ + (p - q) * c₁₀ ≤
        (1 - p) * (P * (1 - z₀)) + q * (P - 1) + (p - q) * (1 + (P - 1)) :=
      add_le_add (add_le_add h₀ h₁) h₁₀
    _ = P * (1 - z) - q := by rw [hz]; ring
    _ ≤ P * (1 - z) := sub_le_self _ hq0

/-- A uniform lower bound on the all-zero incident probability closes
the strengthened recurrence. -/
theorem root_zero_closes_bound {P z c : ℝ} (hP : 0 < P)
    (hz : 1 / P ≤ z) (hc : c ≤ P * (1 - z)) : c ≤ P - 1 := by
  have hmul := (div_le_iff₀ hP).1 hz
  nlinarith

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.Coupling


/-! ===== transplanted module ZeroFreeness.Holant.CouplingGibbs ===== -/
section
set_option autoImplicit true


/-!
# Gibbs laws for finite Holant instances

The state space is the fixed ambient finite powerset.  Deleting an edge
changes the support and the weights, not the state type.  All Gibbs laws
are normalized actual Holant weights, including at zero activities.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Extend the actual Holant weights by zero outside the current edge set. -/
def restrictedWeight (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (S : Finset E) : ℝ :=
  if S ⊆ edges then weight inc f x S else 0

theorem sum_restrictedWeight (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) :
    (∑ S, restrictedWeight inc edges f x S) = partition inc edges f x := by
  unfold restrictedWeight partition
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp

theorem restrictedWeight_nonneg (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ e ∈ edges, 0 ≤ x e) (S : Finset E) :
    0 ≤ restrictedWeight inc edges f x S := by
  unfold restrictedWeight
  split_ifs with h
  · exact weight_nonneg inc edges f x hf hx h
  · exact le_rfl

theorem sum_restrictedWeight_pos (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e) :
    0 < ∑ S, restrictedWeight inc edges f x S := by
  rw [sum_restrictedWeight]
  exact partition_pos inc edges f x hf hf0 hx

/-- The actual finite Holant Gibbs distribution.  Its definition needs
nonnegative activities, with no positive lower bound. -/
def gibbs (inc : E → V → Prop) (edges : Finset E) (f : V → ℕ → ℝ)
    (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hx : ∀ e ∈ edges, 0 ≤ x e) : FinDist (Finset E) :=
  normalizeWeights (restrictedWeight inc edges f x)
    (restrictedWeight_nonneg inc edges f x hf hx)
    (sum_restrictedWeight_pos inc edges f x hf hf0 hx)

@[simp] theorem gibbs_apply (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e) (S : Finset E) :
    (gibbs inc edges f x hf hf0 hx).w S =
      restrictedWeight inc edges f x S / partition inc edges f x := by
  simp only [gibbs, normalizeWeights_apply, sum_restrictedWeight]

/-- One downward signature shift, performed before restricting the arity. -/
def shiftVertex (f : V → ℕ → ℝ) (v : V) : V → ℕ → ℝ :=
  fun w k => if w = v then f w (k + 1) else f w k

theorem shiftVertex_nonneg (f : V → ℕ → ℝ) (v : V)
    (hf : ∀ w k, 0 ≤ f w k) : ∀ w k, 0 ≤ shiftVertex f v w k := by
  intro w k
  unfold shiftVertex
  split_ifs <;> exact hf _ _

theorem shiftVertex_zero_pos (f : V → ℕ → ℝ) (v : V)
    (hf0 : ∀ w, 0 < f w 0) (hf1 : 0 < f v 1) :
    ∀ w, 0 < shiftVertex f v w 0 := by
  intro w
  by_cases h : w = v
  · simpa [shiftVertex, h] using hf1
  · simpa [shiftVertex, h] using hf0 w

/-- All factors except the designated signature, retaining the actual
global activity weight and allowed-edge condition. -/
def exteriorWeight (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (v : V) (S : Finset E) : ℝ :=
  if S ⊆ edges then
    (∏ w ∈ Finset.univ.erase v, f w (selectedDegree inc S w)) * ∏ e ∈ S, x e
  else 0

theorem exteriorWeight_nonneg (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (v : V) (hf : ∀ w k, 0 ≤ f w k)
    (hx : ∀ e ∈ edges, 0 ≤ x e) (S : Finset E) :
    0 ≤ exteriorWeight inc edges f x v S := by
  unfold exteriorWeight
  split_ifs with h
  · exact mul_nonneg (Finset.prod_nonneg fun w _ => hf w _)
      (Finset.prod_nonneg fun e he => hx e (h he))
  · exact le_rfl

theorem restrictedWeight_factor (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (v : V) (S : Finset E) :
    restrictedWeight inc edges f x S =
      exteriorWeight inc edges f x v S * f v (selectedDegree inc S v) := by
  unfold restrictedWeight exteriorWeight weight signatureWeight
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    ring
  · ring

theorem restrictedWeight_shift_factor (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (v : V) (S : Finset E) :
    restrictedWeight inc edges (shiftVertex f v) x S =
      exteriorWeight inc edges f x v S * f v (selectedDegree inc S v + 1) := by
  rw [restrictedWeight_factor inc edges (shiftVertex f v) x v S]
  have hext : exteriorWeight inc edges (shiftVertex f v) x v S =
      exteriorWeight inc edges f x v S := by
    unfold exteriorWeight
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    simp [shiftVertex, (Finset.mem_erase.mp hw).1]
  simp [hext, shiftVertex]

/-- Chen--Gu Lemma 18 for the actual finite-subset Gibbs laws.  The only
input beyond Gibbs well-definedness is the root signature's log-concavity. -/
theorem gibbs_shift_degree_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (v : V)
    (hx : ∀ e ∈ edges, 0 ≤ x e) (hf1 : 0 < (f v).value 1) :
    expectReal
      (gibbs inc edges (shiftVertex (fun w => (f w).value) v) x
        (shiftVertex_nonneg _ v (fun w => (f w).nonneg))
        (shiftVertex_zero_pos _ v (fun w => (f w).zero_pos) hf1) hx)
      (fun S => (selectedDegree inc S v : ℝ)) ≤
    expectReal
      (gibbs inc edges (fun w => (f w).value) x
        (fun w => (f w).nonneg) (fun w => (f w).zero_pos) hx)
      (fun S => (selectedDegree inc S v : ℝ)) := by
  let base := exteriorWeight inc edges (fun w => (f w).value) x v
  have ha : (fun S => base S * (f v).value (selectedDegree inc S v)) =
      restrictedWeight inc edges (fun w => (f w).value) x := by
    funext S
    exact (restrictedWeight_factor inc edges _ x v S).symm
  have hb : (fun S => base S * (f v).value (selectedDegree inc S v + 1)) =
      restrictedWeight inc edges (shiftVertex (fun w => (f w).value) v) x := by
    funext S
    exact (restrictedWeight_shift_factor inc edges _ x v S).symm
  have hZa : 0 < ∑ S, base S * (f v).value (selectedDegree inc S v) := by
    rw [ha]
    exact sum_restrictedWeight_pos inc edges _ x
      (fun w => (f w).nonneg) (fun w => (f w).zero_pos) hx
  have hZb : 0 < ∑ S, base S * (f v).value (selectedDegree inc S v + 1) := by
    rw [hb]
    exact sum_restrictedWeight_pos inc edges _ x
      (shiftVertex_nonneg _ v (fun w => (f w).nonneg))
      (shiftVertex_zero_pos _ v (fun w => (f w).zero_pos) hf1) hx
  have h := shifted_degree_expectation_le (f v) base (fun S => selectedDegree inc S v)
    (exteriorWeight_nonneg inc edges _ x v (fun w => (f w).nonneg) hx) hZa hZb
  simpa only [ha, hb, gibbs] using h

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingGibbs


/-! ===== transplanted module ZeroFreeness.Holant.InstanceSeparator ===== -/
section
set_option autoImplicit true


/-!
# Root separator packets with actual residual exterior instances

The common shell domain is the structurally feasible zero-child support.
Both children expand on this same finite domain; impossible one-child terms
are exactly zero.  Exterior objects are actual normalized residual instances.
-/

namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq E]

namespace NormalizedInstance

theorem oneChild_signature_eq_zeroChild_off_root (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (v : V) (hv : ¬ H.incidence e v) :
    (H.oneChild e he hs).signature v = (H.zeroChild e).signature v := by
  simp only [oneChild, zeroChild, if_neg hv]

theorem oneChild_value_le_zeroChild (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e) (v : V) (k : ℕ) :
    ((H.oneChild e he hs).signature v).value k ≤ ((H.zeroChild e).signature v).value k := by
  by_cases hk : k ≤ selectedDegree H.incidence (H.edges.erase e) v
  · by_cases hv : H.incidence e v
    · simpa only [oneChild, zeroChild, Signature.normalizedResidual_value, if_pos hk,
        if_pos hv, zero_add, H.normalized, div_one, Nat.add_comm] using
        (H.signature v).first_shift_le (H.normalized v) (hs v hv) k
    · rw [H.oneChild_signature_eq_zeroChild_off_root e he hs v hv]
  · simp only [oneChild, zeroChild, Signature.normalizedResidual_value, if_neg hk, le_refl]

/-- Finite structurally feasible shell configurations, with no activity test. -/
def shellStates (H : NormalizedInstance V E) (S : Finset E) : Finset (Finset E) :=
  S.powerset.filter (Feasible H.incidence (realValues H.signature))

@[simp] theorem mem_shellStates (H : NormalizedInstance V E) (S ξ : Finset E) :
    ξ ∈ H.shellStates S ↔ ξ ⊆ S ∧ Feasible H.incidence (realValues H.signature) ξ := by
  simp [shellStates]

theorem empty_mem_shellStates (H : NormalizedInstance V E) (S : Finset E) :
    ∅ ∈ H.shellStates S :=
  (H.mem_shellStates S ∅).2 ⟨Finset.empty_subset S,
    feasible_empty H.incidence _ (fun v => (H.signature v).zero_pos)⟩

end NormalizedInstance

/-- The data furnished by an interaction-graph shell around the root edge. -/
structure RootSeparator (H : NormalizedInstance V E) (e : E) where
  interior : Finset E
  shell : Finset E
  exterior : Finset E
  shell_interior : Disjoint shell interior
  shell_exterior : Disjoint shell exterior
  interior_exterior : Disjoint interior exterior
  cover : shell ∪ (interior ∪ exterior) = H.edges.erase e
  separated : EdgeSeparated H.incidence interior exterior
  root_exterior : ∀ v, ExteriorVertex H.incidence exterior v → ¬ H.incidence e v

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E}

def child (_P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) : NormalizedInstance V E := if b then H.oneChild e he hs else H.zeroChild e

@[simp] theorem child_incidence (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) : (P.child he hs b).incidence = H.incidence := by
  cases b <;> rfl

@[simp] theorem child_edges (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) : (P.child he hs b).edges = H.edges.erase e := by
  cases b <;> rfl

/-- Common domain `Xi_0`; the one-child law will have zero mass at its
structurally impossible states. -/
def states (P : RootSeparator H e) : Finset (Finset E) := (H.zeroChild e).shellStates P.shell

abbrev State (P : RootSeparator H e) := ↥P.states

theorem state_subset (P : RootSeparator H e) (ξ : P.State) : ξ.val ⊆ P.shell :=
  ((H.zeroChild e).mem_shellStates P.shell ξ.val).1 ξ.property |>.1

theorem state_feasible (P : RootSeparator H e) (ξ : P.State) :
    Feasible H.incidence (realValues (H.zeroChild e).signature) ξ.val :=
  ((H.zeroChild e).mem_shellStates P.shell ξ.val).1 ξ.property |>.2

def emptyState (P : RootSeparator H e) : P.State :=
  ⟨∅, (H.zeroChild e).empty_mem_shellStates P.shell⟩

instance (P : RootSeparator H e) : Nonempty P.State := ⟨P.emptyState⟩

theorem exterior_subset (P : RootSeparator H e) : P.exterior ⊆ (H.zeroChild e).edges := by
  rw [NormalizedInstance.zeroChild_edges, ← P.cover]
  exact Finset.subset_union_right.trans Finset.subset_union_right

theorem shell_subset (P : RootSeparator H e) : P.shell ⊆ (H.zeroChild e).edges := by
  rw [NormalizedInstance.zeroChild_edges, ← P.cover]
  exact Finset.subset_union_left

/-- The actual normalized exterior instance at a common shell state. -/
def exteriorInstance (P : RootSeparator H e) (ξ : P.State) : NormalizedInstance V E :=
  (H.zeroChild e).exteriorInstance P.exterior ξ.val
    ((H.zeroChild e).exterior_bound P.exterior ξ.val P.exterior_subset
      ((P.state_subset ξ).trans P.shell_subset)
      (P.shell_exterior.mono_left (P.state_subset ξ))) (P.state_feasible ξ)

@[simp] theorem exteriorInstance_edges (P : RootSeparator H e) (ξ : P.State) :
    (P.exteriorInstance ξ).edges = P.exterior := rfl

theorem exteriorInstance_family (P : RootSeparator H e) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (ξ : P.State) (v : V) :
    (P.exteriorInstance ξ).signature v ∈ residualFamily F :=
  (H.zeroChild e).exteriorInstance_family F (H.zeroChild_family F hF e) _ _ _ _ v

def coefficientReal (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (ξ : P.State) (x : E → ℝ) : ℝ :=
  separatorCoefficient H.incidence P.interior P.exterior ξ.val
    (realValues (P.child he hs b).signature) x

def coefficientComplex (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (ξ : P.State) (z : E → ℂ) : ℂ :=
  separatorCoefficient H.incidence P.interior P.exterior ξ.val
    (complexValues (P.child he hs b).signature) z

/-- Exterior signatures are common to both actual children at all arguments. -/
theorem exterior_signature_common (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : Finset E) :
    exteriorSignature H.incidence P.exterior ξ (complexValues (P.child he hs b).signature) =
      exteriorSignature H.incidence P.exterior ξ (complexValues (H.zeroChild e).signature) := by
  cases b with
  | false => rfl
  | true =>
    funext v k
    unfold exteriorSignature
    split_ifs with hv
    · simp only [child, ↓reduceIte, complexValues,
        H.oneChild_signature_eq_zeroChild_off_root e he hs v (P.root_exterior v hv)]
    · rfl

/-- Structural one-child support is contained in the common zero-child support. -/
theorem survives_imp_common (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : Finset E)
    (hξ : ShellSurvives H.incidence (complexValues (P.child he hs b).signature) ξ) :
    ShellSurvives H.incidence (complexValues (H.zeroChild e).signature) ξ := by
  rw [shell_survives_iff_feasible] at hξ ⊢
  cases b with
  | false => exact hξ
  | true =>
    intro v
    exact lt_of_lt_of_le (hξ v) (H.oneChild_value_le_zeroChild e he hs v _)

/-- The finite-subset separator identity rewritten on the common typed shell
space with actual normalized residual exterior polynomials. -/
theorem complexPartition_expansion (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (z : E → ℂ) :
    (P.child he hs b).toInstance.complexPartition z =
      ∑ ξ : P.State, P.coefficientComplex he hs b ξ z *
        (P.exteriorInstance ξ).toInstance.complexPartition z := by
  unfold Instance.complexPartition
  rw [P.child_incidence, P.child_edges, ← P.cover,
    partition_separator H.incidence P.interior P.shell P.exterior _ z
      P.shell_interior P.shell_exterior P.interior_exterior P.separated
      (signature_complex_zero_tail _)]
  simp_rw [P.exterior_signature_common he hs b]
  trans ∑ ξ ∈ P.states, separatorCoefficient H.incidence P.interior P.exterior ξ
    (complexValues (P.child he hs b).signature) z *
      partition H.incidence P.exterior
        (exteriorSignature H.incidence P.exterior ξ (complexValues (H.zeroChild e).signature)) z
  · symm
    apply Finset.sum_filter_of_ne
    intro ξ _ hn
    rw [← shell_survives_iff_feasible]
    by_contra hf
    have hdead : ¬ ShellSurvives H.incidence (complexValues (P.child he hs b).signature) ξ :=
      fun h => hf (P.survives_imp_common he hs b ξ h)
    exact hn (by rw [separatorCoefficient_zero_of_not_survives _ _ _ _ _ _
      (signature_complex_zero_tail _) hdead, zero_mul])
  · rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro ξ _
    change _ = P.coefficientComplex he hs b ξ z *
      (P.exteriorInstance ξ).toInstance.complexPartition z
    have hq := (H.zeroChild e).exteriorInstance_complexPartition P.exterior ξ.val
      ((H.zeroChild e).exterior_bound P.exterior ξ.val P.exterior_subset
        ((P.state_subset ξ).trans P.shell_subset)
        (P.shell_exterior.mono_left (P.state_subset ξ))) (P.state_feasible ξ) z
    change (P.exteriorInstance ξ).toInstance.complexPartition z = _ at hq
    rw [hq]
    rfl

/-- Complex coefficients agree with their real evaluations coordinatewise. -/
theorem coefficientComplex_ofReal (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : P.State) (x : E → ℝ) :
    P.coefficientComplex he hs b ξ (fun e => (x e : ℂ)) =
      (P.coefficientReal he hs b ξ x : ℂ) := by
  simp [coefficientComplex, coefficientReal, separatorCoefficient, partition, weight,
    signatureWeight, complexValues, realValues, interiorSignature, apply_ite Complex.ofReal]

theorem realPartition_expansion (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ) :
    (P.child he hs b).toInstance.realPartition x =
      ∑ ξ : P.State, P.coefficientReal he hs b ξ x *
        (P.exteriorInstance ξ).toInstance.realPartition x := by
  have h := P.complexPartition_expansion he hs b (fun e => (x e : ℂ))
  simp_rw [Instance.complexPartition_ofReal, P.coefficientComplex_ofReal] at h
  exact_mod_cast h

theorem interior_subset (P : RootSeparator H e) : P.interior ⊆ H.edges.erase e := by
  rw [← P.cover]
  exact Finset.subset_union_left.trans Finset.subset_union_right

theorem coefficientReal_nonneg (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : P.State) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) : 0 ≤ P.coefficientReal he hs b ξ x := by
  apply separatorCoefficient_nonneg
  · exact fun v k => ((P.child he hs b).signature v).nonneg k
  · exact fun a ha => hx a (P.interior_subset ha)
  · exact fun a ha => hx a (P.shell_subset (P.state_subset ξ ha))

theorem child_real_pos (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    0 < (P.child he hs b).toInstance.realPartition x :=
  (P.child he hs b).toInstance.realPartition_pos x (by simpa using hx)

theorem exterior_real_pos (P : RootSeparator H e) (ξ : P.State) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    0 < (P.exteriorInstance ξ).toInstance.realPartition x :=
  (P.exteriorInstance ξ).toInstance.realPartition_pos x
    (fun a ha => hx a (P.exterior_subset ha))

/-- The exact real shell masses on the common feasible shell space. -/
def law (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    PottsCI.FinDist P.State where
  w ξ := P.coefficientReal he hs b ξ x *
    (P.exteriorInstance ξ).toInstance.realPartition x /
      (P.child he hs b).toInstance.realPartition x
  nonneg ξ := div_nonneg
    (mul_nonneg (P.coefficientReal_nonneg he hs b ξ x hx) (P.exterior_real_pos ξ x hx).le)
    (P.child_real_pos he hs b x hx).le
  sum_one := by
    rw [← Finset.sum_div, ← P.realPartition_expansion he hs b x,
      div_self (P.child_real_pos he hs b x hx).ne']

/-- The additive error never divides by a local coefficient, so zero
activities and zero real local coefficients cause no singularity. -/
def localError (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (ξ : P.State) (x : E → ℝ) (z : E → ℂ) : ℂ :=
  (P.coefficientComplex he hs b ξ z - (P.coefficientReal he hs b ξ x : ℂ)) *
    (P.exteriorInstance ξ).toInstance.complexPartition z /
      ((P.child he hs b).toInstance.realPartition x : ℂ)

/-- The exact normalized response is `M + E`, with `M` averaged against the
actual real shell weights and `E` additive in local coefficients. -/
theorem response_eq_average_add_error (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (z : E → ℂ) :
    (P.child he hs b).toInstance.complexPartition z /
        ((P.child he hs b).toInstance.realPartition x : ℂ) =
      (∑ ξ : P.State, ((P.law he hs b x hx).w ξ : ℂ) *
        ((P.exteriorInstance ξ).toInstance.complexPartition z /
          ((P.exteriorInstance ξ).toInstance.realPartition x : ℂ))) +
      ∑ ξ : P.State, P.localError he hs b ξ x z := by
  rw [P.complexPartition_expansion, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ξ _
  have hq : ((P.exteriorInstance ξ).toInstance.realPartition x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (P.exterior_real_pos ξ x hx).ne'
  have hp : ((P.child he hs b).toInstance.realPartition x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (P.child_real_pos he hs b x hx).ne'
  simp only [law, localError, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp
  ring

end RootSeparator
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.InstanceSeparator


/-! ===== transplanted module ZeroFreeness.Potts.Model.Real.Model ===== -/
section
set_option autoImplicit true


/-!
# The finite Potts model with pinned boundary data

This file contains only the elementary model layer used by the coupling-
independence arguments.  A pinning is represented by its graph of free
vertices and, at each free vertex, the number of pinned neighbours of each
colour.  We define the soft Potts weight, partition function, normalized Gibbs
law, and the hard endpoint.

The final part proves a self-contained finite greedy list-colouring theorem and
uses it to establish hard feasibility when the number of colours is at least
the maximum constraint degree plus two.
-/

namespace PottsCI

open Finset

attribute [local instance] Classical.propDecidable

variable {V : Type*} {C : Type*}
variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The data left after some vertices have been pinned: the simple graph on the
free vertices and the number of pinned neighbours of every colour. -/
structure PinningData (V C : Type*) where
  /-- The graph induced by the free vertices. -/
  graph : SimpleGraph V
  /-- `boundaryCount u c` is the number of pinned neighbours of `u` coloured
  `c`. -/
  boundaryCount : V → C → ℕ

namespace PinningData

variable (I : PinningData V C)

/-- The number of free-edge and pinned-neighbour constraints incident to `u`.
-/
noncomputable def constraintDegree (u : V) : ℕ :=
  I.graph.degree u + ∑ c, I.boundaryCount u c

/-- Every free vertex has total constraint degree at most `Δ`. -/
def DegreeBound (Δ : ℕ) : Prop := ∀ u, I.constraintDegree u ≤ Δ

/-! ## Soft Potts weights -/

/-- The antiferromagnetic Potts factor on one free edge: `x` for equal
colours, and `1` for unequal colours. -/
def edgeFactor (x : ℝ) (σ : V → C) (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v => if σ u = σ v then x else 1, fun u v => by simp [eq_comm]⟩ e

omit [Fintype V] [DecidableEq V] [Fintype C] in
@[simp]
lemma edgeFactor_mk (x : ℝ) (σ : V → C) (u v : V) :
    edgeFactor x σ s(u, v) = if σ u = σ v then x else 1 := rfl

/-- The unnormalized Potts weight of a colouring of the free vertices. -/
noncomputable def weight (x : ℝ) (σ : V → C) : ℝ :=
  (∏ u, x ^ I.boundaryCount u (σ u)) *
    ∏ e ∈ I.graph.edgeFinset, edgeFactor x σ e

/-- The pinned Potts partition function. -/
noncomputable def partition (x : ℝ) : ℝ :=
  ∑ σ : V → C, I.weight x σ

omit [DecidableEq V] [Fintype C] in
lemma weight_nonneg {x : ℝ} (hx : 0 ≤ x) (σ : V → C) : 0 ≤ I.weight x σ := by
  unfold weight
  refine mul_nonneg (Finset.prod_nonneg fun u _ => pow_nonneg hx _)
    (Finset.prod_nonneg fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact zero_le_one

omit [DecidableEq V] [Fintype C] in
lemma weight_pos {x : ℝ} (hx : 0 < x) (σ : V → C) : 0 < I.weight x σ := by
  unfold weight
  refine mul_pos (Finset.prod_pos fun u _ => pow_pos hx _)
    (Finset.prod_pos fun e _ => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeFactor_mk]
    split
    · exact hx
    · exact one_pos

lemma partition_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I.partition x :=
  Finset.sum_nonneg fun σ _ => I.weight_nonneg hx σ

lemma partition_pos_of_parameter_pos [Nonempty C] {x : ℝ} (hx : 0 < x) :
    0 < I.partition x :=
  Finset.sum_pos (fun σ _ => I.weight_pos hx σ) Finset.univ_nonempty

/-- The normalized Gibbs law.  Its two proof arguments make explicit that the
parameter is nonnegative and that the normalizing partition function is
strictly positive. -/
noncomputable def gibbs (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) :
    FinDist (V → C) where
  w := fun σ => I.weight x σ / I.partition x
  nonneg := fun σ => div_nonneg (I.weight_nonneg hx σ) hZ.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

/-! ## The hard endpoint -/

/-- A hard colouring is proper on the free graph and avoids every colour
already present at a pinned neighbour. -/
def HardAdmissible (σ : V → C) : Prop :=
  (∀ u v, I.graph.Adj u v → σ u ≠ σ v) ∧
    ∀ u, I.boundaryCount u (σ u) = 0

omit [DecidableEq V] [Fintype C] in
/-- At the hard endpoint the Potts weight is the indicator of hard
admissibility. -/
lemma weight_zero_eq (σ : V → C) :
    I.weight 0 σ = if I.HardAdmissible σ then 1 else 0 := by
  unfold weight
  by_cases h : I.HardAdmissible σ
  · rw [if_pos h]
    obtain ⟨hproper, hboundary⟩ := h
    have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 1 :=
      Finset.prod_eq_one fun u _ => by rw [hboundary u, pow_zero]
    have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have hadj : I.graph.Adj u v := (SimpleGraph.mem_edgeSet _).mp he
        rw [edgeFactor_mk, if_neg (hproper u v hadj)]
    rw [hboundaryProduct, hedgeProduct, one_mul]
  · rw [if_neg h]
    by_cases hproper : ∀ u v, I.graph.Adj u v → σ u ≠ σ v
    · have hboundary : ¬ ∀ u, I.boundaryCount u (σ u) = 0 :=
        fun hb => h ⟨hproper, hb⟩
      push Not at hboundary
      obtain ⟨u₀, hu₀⟩ := hboundary
      have hboundaryProduct : ∏ u, (0 : ℝ) ^ I.boundaryCount u (σ u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u₀) (by rw [zero_pow hu₀])
      rw [hboundaryProduct, zero_mul]
    · push Not at hproper
      obtain ⟨u, v, hadj, heq⟩ := hproper
      have hmem : s(u, v) ∈ I.graph.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact (SimpleGraph.mem_edgeSet _).mpr hadj
      have hedgeProduct : ∏ e ∈ I.graph.edgeFinset, edgeFactor 0 σ e = 0 :=
        Finset.prod_eq_zero hmem (by rw [edgeFactor_mk, if_pos heq])
      rw [hedgeProduct, mul_zero]

/-! ## A finite greedy list-colouring theorem -/

omit [Fintype C] in
/-- A finite simple graph is list-colourable whenever every vertex list has
more colours than the vertex degree.  This elementary theorem is stated
independently of the Potts model so that the only graph argument used for hard
feasibility is explicit. -/
lemma exists_proper_listColoring [Nonempty C] (G : SimpleGraph V) (L : V → Finset C)
    (hL : ∀ u, G.degree u + 1 ≤ (L u).card) :
    ∃ σ : V → C, (∀ u v, G.Adj u v → σ u ≠ σ v) ∧ ∀ u, σ u ∈ L u := by
  have colourSubset : ∀ s : Finset V, ∃ σ : V → C,
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → σ u ≠ σ v) ∧
        ∀ u ∈ s, σ u ∈ L u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Classical.arbitrary C, by simp, by simp⟩
    | @insert u₀ s hu₀ ih =>
      obtain ⟨σ, hproper, hlist⟩ := ih
      have husedCard : ((s.filter fun v => G.Adj u₀ v).image σ).card < (L u₀).card := by
        have himage : ((s.filter fun v => G.Adj u₀ v).image σ).card ≤
            (s.filter fun v => G.Adj u₀ v).card := Finset.card_image_le
        have hneighbours : (s.filter fun v => G.Adj u₀ v).card ≤ G.degree u₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun v hv => ?_
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hv).2
        have hlistSize := hL u₀
        omega
      have hfresh : (L u₀ \ ((s.filter fun v => G.Adj u₀ v).image σ)).Nonempty := by
        rw [← Finset.card_pos]
        have hdiff := Finset.le_card_sdiff ((s.filter fun v => G.Adj u₀ v).image σ) (L u₀)
        omega
      obtain ⟨c₀, hc₀⟩ := hfresh
      have hc₀List : c₀ ∈ L u₀ := (Finset.mem_sdiff.mp hc₀).1
      have hc₀Fresh : c₀ ∉ (s.filter fun v => G.Adj u₀ v).image σ :=
        (Finset.mem_sdiff.mp hc₀).2
      refine ⟨Function.update σ u₀ c₀, ?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact absurd hadj G.irrefl
        · have hvne : v ≠ u := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hvne]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv', hadj⟩, hcc.symm⟩)
        · have hune : u ≠ v := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg hune]
          intro hcc
          exact hc₀Fresh
            (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu', hadj.symm⟩, hcc⟩)
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          have hvne : v ≠ u₀ := fun h => hu₀ (h ▸ hv')
          rw [Function.update_apply, Function.update_apply, if_neg hune, if_neg hvne]
          exact hproper u hu' v hv' hadj
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rw [Function.update_apply, if_pos rfl]
          exact hc₀List
        · have hune : u ≠ u₀ := fun h => hu₀ (h ▸ hu')
          rw [Function.update_apply, if_neg hune]
          exact hlist u hu'
  obtain ⟨σ, hproper, hlist⟩ := colourSubset Finset.univ
  exact ⟨σ,
    fun u v hadj => hproper u (Finset.mem_univ u) v (Finset.mem_univ v) hadj,
    fun u => hlist u (Finset.mem_univ u)⟩

/-- The hard effective list at `u`: the colours absent from its pinned
neighbourhood. -/
noncomputable def hardList (u : V) : Finset C :=
  Finset.univ.filter fun c => I.boundaryCount u c = 0

omit [DecidableEq V] [DecidableEq C] in
/-- Under `q ≥ Δ + 2`, every hard effective list has at least two more
colours than the free degree. -/
lemma card_hardList {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) (u : V) :
    I.graph.degree u + 2 ≤ (I.hardList u).card := by
  have hsplit : (Finset.univ.filter fun c => I.boundaryCount u c = 0).card +
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card = Fintype.card C := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hforbidden : (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card ≤
      ∑ c, I.boundaryCount u c := by
    calc
      (Finset.univ.filter fun c => ¬ I.boundaryCount u c = 0).card =
          ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0), 1 := by
            rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c => ¬ I.boundaryCount u c = 0),
          I.boundaryCount u c := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hcpos := (Finset.mem_filter.mp hc).2
            omega
      _ ≤ ∑ c, I.boundaryCount u c := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro c _ _
            exact Nat.zero_le _
  have htotal := hdegree u
  unfold constraintDegree at htotal
  unfold hardList
  omega

/-- Hard feasibility for finite pinned Potts instances. -/
lemma exists_hardAdmissible [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) :
    ∃ σ : V → C, I.HardAdmissible σ := by
  obtain ⟨σ, hproper, hlist⟩ := exists_proper_listColoring I.graph I.hardList (fun u => by
    have hsize := I.card_hardList hdegree hcolours u
    omega)
  refine ⟨σ, hproper, fun u => ?_⟩
  exact (Finset.mem_filter.mp (hlist u)).2

/-- The hard partition function is positive under `q ≥ Δ + 2`. -/
lemma partition_zero_pos [Nonempty C] {Δ : ℕ} (hdegree : I.DegreeBound Δ)
    (hcolours : Δ + 2 ≤ Fintype.card C) : 0 < I.partition 0 := by
  obtain ⟨σ₀, hσ₀⟩ := I.exists_hardAdmissible hdegree hcolours
  have hweight : I.weight 0 σ₀ = 1 := by
    rw [I.weight_zero_eq, if_pos hσ₀]
  have hle : I.weight 0 σ₀ ≤ I.partition 0 :=
    Finset.single_le_sum (f := fun σ => I.weight 0 σ)
      (fun σ _ => I.weight_nonneg le_rfl σ) (Finset.mem_univ σ₀)
  rw [hweight] at hle
  linarith

/-- Positivity of the partition function throughout the nonnegative soft
regime, including the hard endpoint under the degree and colour assumptions.
-/
lemma partition_pos [Nonempty C] {Δ : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hdegree : I.DegreeBound Δ) (hcolours : Δ + 2 ≤ Fintype.card C) :
    0 < I.partition x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · rw [← hzero]
    exact I.partition_zero_pos hdegree hcolours
  · exact I.partition_pos_of_parameter_pos hpos

end PinningData

end PottsCI


end -- module ZeroFreeness.Potts.Model.Real.Model


/-! ===== transplanted module ZeroFreeness.Potts.Geometry.Separator ===== -/
section
set_option autoImplicit true


/-!
# Exact Potts factorization across a separator

The free vertex set is explicitly `U ⊕ (S ⊕ O)`. Only the absence of
`U`--`O` edges is assumed. Boundary-count factors and all actual graph-edge
factors are split into inside and exterior factors, then the original finite
partition sum is factored. The exterior factors are independent of the
inside coloring. All algebra works over any commutative semiring, hence
both for real activities and for complex activities, including zero.
-/

namespace ZeroFreeness.Potts.Separator

open PottsCI PottsCI.FinDist
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable section

local instance (priority := 2000) (A B : Type*) : DecidableEq (A → B) := Classical.decEq _

variable {U S O C R : Type*}

abbrev Vertex (U S O : Type*) := U ⊕ (S ⊕ O)

/-- Assemble the three pieces of a coloring. -/
def join (α : U → C) (ξ : S → C) (ζ : O → C) : Vertex U S O → C :=
  Sum.elim α (Sum.elim ξ ζ)

/-- The separator restriction of a full free coloring. -/
def shell (σ : Vertex U S O → C) : S → C := fun s => σ (Sum.inr (Sum.inl s))

/-- Colorings split bijectively into separator, inside, and outside colorings. -/
def coloringEquiv : (Vertex U S O → C) ≃ (S → C) × ((U → C) × (O → C)) where
  toFun σ := (shell σ, (fun u => σ (Sum.inl u)), fun o => σ (Sum.inr (Sum.inr o)))
  invFun p := join p.2.1 p.1 p.2.2
  left_inv σ := by funext v; rcases v with u | s | o <;> rfl
  right_inv p := by cases p with | mk ξ p => cases p; rfl

/-- A true graph separator: no free edge joins inside directly to outside. -/
def Separates (I : PinningData (Vertex U S O) C) : Prop :=
  ∀ u o, ¬ I.graph.Adj (Sum.inl u) (Sum.inr (Sum.inr o))

section Weight

variable [CommSemiring R]

/-- The actual Potts edge factor, over an arbitrary commutative semiring. -/
def edgeWeight {V : Type*} (z : R) (σ : V → C) (e : Sym2 V) : R :=
  Sym2.lift ⟨fun u v => if σ u = σ v then z else 1, fun u v => by simp [eq_comm]⟩ e

@[simp] theorem edgeWeight_mk {V : Type*} (z : R) (σ : V → C) (u v : V) :
    edgeWeight z σ s(u, v) = if σ u = σ v then z else 1 := rfl

/-- A partial coloring supplies factors only when both ends have a color. -/
def partialEdgeWeight (z : R) (σ : Vertex U S O → Option C) (e : Sym2 (Vertex U S O)) : R :=
  Sym2.lift ⟨fun u v => if ∃ c, σ u = some c ∧ σ v = some c then z else 1,
    fun u v => by simp [and_comm]⟩ e

@[simp] theorem partialEdgeWeight_mk (z : R) (σ : Vertex U S O → Option C)
    (u v : Vertex U S O) :
    partialEdgeWeight z σ s(u, v) =
      if ∃ c, σ u = some c ∧ σ v = some c then z else 1 := rfl

end Weight

def insideColor (α : U → C) (ξ : S → C) : Vertex U S O → Option C :=
  Sum.elim (fun u => some (α u)) (Sum.elim (fun s => some (ξ s)) (fun _ => none))

def exteriorColor (ξ : S → C) (ζ : O → C) : Vertex U S O → Option C :=
  Sum.elim (fun _ => none) (Sum.elim (fun s => some (ξ s)) (fun o => some (ζ o)))

def isOutside : Vertex U S O → Prop := Sum.elim (fun _ => False) (Sum.elim (fun _ => False) (fun _ => True))

def touchesOutside (e : Sym2 (Vertex U S O)) : Prop :=
  Sym2.lift ⟨fun u v => isOutside u ∨ isOutside v, fun u v => by simp [or_comm]⟩ e

@[simp] theorem touchesOutside_mk (u v : Vertex U S O) :
    touchesOutside s(u, v) ↔ isOutside u ∨ isOutside v := Iff.rfl

section Finite

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C] [CommSemiring R]

/-- Original free-vertex Potts weight, with every boundary and edge factor. -/
def weight (I : PinningData (Vertex U S O) C) (z : R) (σ : Vertex U S O → C) : R :=
  (∏ v, z ^ I.boundaryCount v (σ v)) * ∏ e ∈ I.graph.edgeFinset, edgeWeight z σ e

/-- Original free-vertex finite partition sum. -/
def partition (I : PinningData (Vertex U S O) C) (z : R) : R :=
  ∑ σ : Vertex U S O → C, weight I z σ

/-- Exactly those factors involving no outside vertex. -/
def insideWeight (I : PinningData (Vertex U S O) C) (z : R) (α : U → C) (ξ : S → C) : R :=
  ((∏ u, z ^ I.boundaryCount (Sum.inl u) (α u)) *
    (∏ s, z ^ I.boundaryCount (Sum.inr (Sum.inl s)) (ξ s))) *
    ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      partialEdgeWeight z (insideColor α ξ) e

/-- Exactly those factors involving an outside free vertex; this expression
has no inside-color argument. -/
def exteriorWeight (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) (ζ : O → C) : R :=
  (∏ o, z ^ I.boundaryCount (Sum.inr (Sum.inr o)) (ζ o)) *
    ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      partialEdgeWeight z (exteriorColor ξ ζ) e

/-- The bounded inside polynomial `D` from the paper. -/
def insidePartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ α : U → C, insideWeight I z α ξ

/-- The exterior partition sum after fixing the separator coloring. -/
def exteriorPartition (I : PinningData (Vertex U S O) C) (z : R) (ξ : S → C) : R :=
  ∑ ζ : O → C, exteriorWeight I z ξ ζ

omit [Fintype U] [Fintype S] [Fintype O] [Fintype C] in
lemma edgeWeight_eq_inside (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : ¬ touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (insideColor α ξ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, insideColor, join, eq_comm]
    all_goals split_ifs <;> simp_all

omit [Fintype C] in
lemma edgeWeight_eq_exterior (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C)
    (e : Sym2 (Vertex U S O)) (he : e ∈ I.graph.edgeFinset) (hout : touchesOutside e) :
    edgeWeight z (join α ξ ζ) e = partialEdgeWeight z (exteriorColor ξ ζ) e := by
  induction e using Sym2.ind with
  | _ v w =>
    have hadj : I.graph.Adj v w := (SimpleGraph.mem_edgeFinset.mp he)
    rcases v with u | s | o <;> rcases w with u' | s' | o'
    all_goals simp_all [touchesOutside_mk, isOutside, exteriorColor, join, eq_comm]
    all_goals first
      | exact (hsep _ _ hadj).elim
      | exact (hsep _ _ hadj.symm).elim
      | split_ifs <;> simp_all

omit [Fintype C] in
/-- The weight factorization is proved from the original graph edges and
the absence of inside--outside edges, with no partition identity assumed. -/
theorem weight_join (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (z : R) (α : U → C) (ξ : S → C) (ζ : O → C) :
    weight I z (join α ξ ζ) = insideWeight I z α ξ * exteriorWeight I z ξ ζ := by
  have hin : (∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter (fun e => ¬ touchesOutside e),
        partialEdgeWeight z (insideColor α ξ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_inside z α ξ ζ e (Finset.mem_filter.mp he).2
  have hout : (∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
      edgeWeight z (join α ξ ζ) e) =
      ∏ e ∈ I.graph.edgeFinset.filter touchesOutside,
        partialEdgeWeight z (exteriorColor ξ ζ) e := by
    apply Finset.prod_congr rfl
    intro e he
    exact edgeWeight_eq_exterior I hsep z α ξ ζ e
      (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  unfold weight insideWeight exteriorWeight
  rw [← Finset.prod_filter_mul_prod_filter_not I.graph.edgeFinset touchesOutside]
  rw [hin, hout]
  simp only [Fintype.prod_sum_type, join, Sum.elim_inl, Sum.elim_inr]
  ring

omit [CommSemiring R] in
/-- Finite colorings split into independent sums over the three pieces. -/
theorem sum_colorings {M : Type*} [AddCommMonoid M] (f : (Vertex U S O → C) → M) :
    (∑ σ : Vertex U S O → C, f σ) =
      ∑ ξ : S → C, ∑ α : U → C, ∑ ζ : O → C, f (join α ξ ζ) := by
  rw [Fintype.sum_equiv coloringEquiv _
    (fun p : (S → C) × ((U → C) × (O → C)) => f (join p.2.1 p.1 p.2.2))
      (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]

/-- Reindex the original finite sum by the three actual coloring pieces. -/
theorem partition_eq_triple_sum (I : PinningData (Vertex U S O) C) (z : R) :
    partition I z = ∑ ξ : S → C, ∑ α : U → C, ∑ ζ : O → C, weight I z (join α ξ ζ) := by
  unfold partition
  rw [Fintype.sum_equiv coloringEquiv _
    (fun p : (S → C) × ((U → C) × (O → C)) => weight I z (join p.2.1 p.1 p.2.2))
      (fun σ => by congr 1; exact (coloringEquiv.left_inv σ).symm)]
  simp only [Fintype.sum_prod_type]

/-- Exact separator partition factorization, at every activity including zero. -/
theorem partition_factorization (I : PinningData (Vertex U S O) C) (hsep : Separates I) (z : R) :
    partition I z = ∑ ξ : S → C, insidePartition I z ξ * exteriorPartition I z ξ := by
  rw [partition_eq_triple_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  simp_rw [weight_join I hsep]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

end Finite

section Real

variable [Fintype U] [Fintype S] [Fintype O] [Fintype C]

omit [Fintype C] in
/-- The real specialization is exactly the pre-existing Potts weight. -/
theorem weight_real (I : PinningData (Vertex U S O) C) (x : ℝ) (σ : Vertex U S O → C) :
    weight I x σ = I.weight x σ := rfl

/-- The partition factorized above is the actual original real Potts partition. -/
theorem partition_real (I : PinningData (Vertex U S O) C) (x : ℝ) :
    partition I x = I.partition x := rfl

/-- The paper's finite-sum separator formula for the actual real model. -/
theorem real_partition_factorization (I : PinningData (Vertex U S O) C)
    (hsep : Separates I) (x : ℝ) :
    I.partition x = ∑ ξ : S → C, insidePartition I x ξ * exteriorPartition I x ξ :=
  partition_factorization I hsep x

/-- The shell marginal is the actual pushforward of the normalized Gibbs law. -/
def shellMarginal (I : PinningData (Vertex U S O) C) (x : ℝ) (hx : 0 ≤ x)
    (hZ : 0 < I.partition x) : FinDist (S → C) :=
  mapLaw (I.gibbs x hx hZ) shell

/-- The paper's shell-marginal formula, proved from the actual Gibbs
pushforward and the separator's original finite sum. -/
theorem shellMarginal_apply (I : PinningData (Vertex U S O) C) (hsep : Separates I)
    (x : ℝ) (hx : 0 ≤ x) (hZ : 0 < I.partition x) (ξ : S → C) :
    (shellMarginal I x hx hZ).w ξ =
      insidePartition I x ξ * exteriorPartition I x ξ / I.partition x := by
  simp only [shellMarginal, mapLaw, FinDist.bind, FinDist.pure, PinningData.gibbs]
  change (∑ σ : Vertex U S O → C,
    (weight I x σ / I.partition x) * (if ξ = shell σ then 1 else 0)) = _
  rw [sum_colorings]
  simp_rw [weight_join I hsep]
  change (∑ η : S → C, ∑ α : U → C, ∑ ζ : O → C,
    (insideWeight I x α η * exteriorWeight I x η ζ / I.partition x) *
      (if ξ = η then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

end Real

end

end ZeroFreeness.Potts.Separator


end -- module ZeroFreeness.Potts.Geometry.Separator


/-! ===== transplanted module ZeroFreeness.Potts.Geometry.BFSShells ===== -/
section
set_option autoImplicit true


/-! Actual BFS balls and shells, their separator decomposition, and bounded
degree volume estimates. Disconnected vertices are kept outside every ball. -/
namespace ZeroFreeness.BFS
open Finset PottsCI
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V]

def ball (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w ≤ r

def shell (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  univ.filter fun w => G.Reachable v w ∧ G.dist v w = r

@[simp] lemma mem_ball {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ ball G v r ↔ G.Reachable v w ∧ G.dist v w ≤ r := by simp [ball]

@[simp] lemma mem_shell {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ shell G v r ↔ G.Reachable v w ∧ G.dist v w = r := by simp [shell]

lemma center_mem_ball (G : SimpleGraph V) (v : V) (r : ℕ) : v ∈ ball G v r := by
  exact mem_ball.mpr ⟨SimpleGraph.Reachable.refl v, by simp⟩

@[simp] lemma ball_zero (G : SimpleGraph V) (v : V) : ball G v 0 = {v} := by
  ext w
  simp only [mem_ball, Nat.le_zero, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    exact (hr.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨SimpleGraph.Reachable.refl _, by simp⟩

lemma ball_mono (G : SimpleGraph V) (v : V) {r s : ℕ} (hrs : r ≤ s) :
    ball G v r ⊆ ball G v s := by
  intro w hw
  exact mem_ball.mpr ⟨(mem_ball.mp hw).1, (mem_ball.mp hw).2.trans hrs⟩

lemma shells_disjoint (G : SimpleGraph V) (v : V) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (shell G v r) (shell G v s) := by
  apply disjoint_left.mpr
  intro w hw hs
  exact hrs ((mem_shell.mp hw).2.symm.trans (mem_shell.mp hs).2)

lemma ball_succ_eq_union_shell (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = ball G v r ∪ shell G v (r + 1) := by
  ext w
  simp only [mem_ball, mem_union, mem_shell]
  constructor
  · rintro ⟨hr, hd⟩
    by_cases hle : G.dist v w ≤ r
    · exact Or.inl ⟨hr, hle⟩
    · exact Or.inr ⟨hr, by omega⟩
  · rintro (⟨hr, hd⟩ | ⟨hr, hd⟩) <;> exact ⟨hr, by omega⟩

lemma shell_succ_disjoint_ball (G : SimpleGraph V) (v : V) (r : ℕ) :
    Disjoint (shell G v (r + 1)) (ball G v r) := by
  apply disjoint_left.mpr
  intro w hw hb
  have hs := (mem_shell.mp hw).2
  have hd := (mem_ball.mp hb).2
  omega

lemma adjacent_mem_ball_succ {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (huw : G.Adj u w) : w ∈ ball G v (r + 1) := by
  obtain ⟨hr, hd⟩ := mem_ball.mp hu
  refine mem_ball.mpr ⟨hr.trans huw.reachable, ?_⟩
  have ht := huw.reachable.dist_triangle_right v
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr huw] at ht
  omega

/-- A shell of width one already blocks all direct inside--outside edges. -/
theorem no_edge_inside_outside {G : SimpleGraph V} {v u w : V} {r : ℕ}
    (hu : u ∈ ball G v r) (hw : w ∉ ball G v (r + 1)) : ¬ G.Adj u w :=
  fun hadj => hw (adjacent_mem_ball_succ hu hadj)

theorem walk_hits_shell {G : SimpleGraph V} {v u w : V} {r : ℕ} (p : G.Walk u w) :
    u ∈ ball G v r → w ∉ ball G v (r + 1) → ∃ s ∈ p.support, s ∈ shell G v (r + 1) := by
  induction p with
  | nil =>
    intro hi ho
    exact (ho (ball_mono G v (by omega) hi)).elim
  | @cons u z w hadj p ih =>
    intro hi ho
    by_cases hz : z ∈ ball G v r
    · obtain ⟨s, hsp, hss⟩ := ih hz ho
      exact ⟨s, by simp [hsp], hss⟩
    · have hz' := adjacent_mem_ball_succ hi hadj
      rw [ball_succ_eq_union_shell, mem_union] at hz'
      exact ⟨z, by simp, hz'.resolve_left hz⟩

/-- Every ball vertex except the center has a predecessor in the previous
ball, obtained from an actual shortest walk. -/
theorem ball_succ_eq_neighbors (G : SimpleGraph V) (v : V) (r : ℕ) :
    ball G v (r + 1) = insert v ((ball G v r).biUnion fun w => G.neighborFinset w) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hr, hd⟩ := mem_ball.mp hw
    obtain ⟨p, hp⟩ := hr.symm.exists_walk_length_eq_dist
    rw [SimpleGraph.dist_comm] at hp
    cases p with
    | nil => simp
    | @cons w z v hwz p =>
      have hdist : G.dist v z ≤ r := by
        have hle := SimpleGraph.dist_le p
        rw [SimpleGraph.dist_comm] at hle
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨z, mem_ball.mpr ⟨p.reachable.symm, hdist⟩, by simpa using hwz.symm⟩)
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact center_mem_ball G _ (r + 1)
    · obtain ⟨z, hz, hzw⟩ := mem_biUnion.mp hw
      exact adjacent_mem_ball_succ hz (by simpa using hzw)

theorem ball_card_succ_le (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v (r + 1)).card ≤ 1 + Δ * (ball G v r).card := by
  rw [ball_succ_eq_neighbors]
  calc
    _ ≤ ((ball G v r).biUnion fun w => G.neighborFinset w).card + 1 := card_insert_le _ _
    _ ≤ (∑ w ∈ ball G v r, (G.neighborFinset w).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ (∑ _w ∈ ball G v r, Δ) + 1 := Nat.add_le_add_right
      (sum_le_sum fun w _ => by simpa using hdeg w) _
    _ = 1 + Δ * (ball G v r).card := by simp [Nat.mul_comm, Nat.add_comm]

/-- The volume bound is derived from maximum degree, without a pre-supplied
ball-size assumption. -/
theorem ball_card_le_pow (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) : (ball G v r).card ≤ (Δ + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hb := ball_card_succ_le G v r Δ hdeg
    have hp : 0 < (Δ + 1) ^ r := pow_pos (by omega) _
    rw [pow_succ]
    nlinarith

/-- The usual geometric-series volume bound, valid also at degrees zero
and one without division by `Δ - 1`. -/
theorem ball_card_le_geom (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) :
    (ball G v r).card ≤ ∑ k ∈ range (r + 1), Δ ^ k := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ 1 + Δ * (ball G v r).card := ball_card_succ_le G v r Δ hdeg
      _ ≤ 1 + Δ * ∑ k ∈ range (r + 1), Δ ^ k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left Δ ih) 1
      _ = ∑ k ∈ range (r + 1 + 1), Δ ^ k := by
        rw [sum_range_succ' (fun k => Δ ^ k) (r + 1)]
        simp_rw [pow_succ']
        rw [← mul_sum]
        simp [Nat.add_comm]

/-- An empty shell forces the whole root component into the preceding ball. -/
theorem reachable_mem_ball_of_shell_empty (G : SimpleGraph V) (v : V) (r : ℕ)
    (hs : shell G v (r + 1) = ∅) {w : V} (hr : G.Reachable v w) :
    w ∈ ball G v r := by
  by_contra hw
  have ho : w ∉ ball G v (r + 1) := by
    simpa [ball_succ_eq_union_shell, hs] using hw
  obtain ⟨p⟩ := hr
  obtain ⟨s, _, hss⟩ := walk_hits_shell p (center_mem_ball G v r) ho
  simp [hs] at hss

theorem component_card_le_geom_of_shell_empty (G : SimpleGraph V) (v : V) (r Δ : ℕ)
    (hdeg : ∀ w, G.degree w ≤ Δ) (hs : shell G v (r + 1) = ∅) :
    (univ.filter fun w => G.Reachable v w).card ≤ ∑ k ∈ range (r + 1), Δ ^ k := by
  refine (card_le_card ?_).trans (ball_card_le_geom G v r Δ hdeg)
  intro w hw
  exact reachable_mem_ball_of_shell_empty G v r hs (mem_filter.mp hw).2

/-- Label the first `R` positive-distance shells. Vertices beyond the
chosen radius, the center, and disconnected vertices receive no label. -/
def shellLabel (G : SimpleGraph V) (v : V) (R : ℕ) (w : V) : Option (Fin R) :=
  if h : G.Reachable v w ∧ 0 < G.dist v w ∧ G.dist v w ≤ R
  then some ⟨G.dist v w - 1, by omega⟩ else none

@[simp] theorem shellLabel_eq_some_iff (G : SimpleGraph V) (v w : V)
    (R : ℕ) (i : Fin R) :
    shellLabel G v R w = some i ↔ w ∈ shell G v (i.val + 1) := by
  unfold shellLabel
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, mem_shell]
    exact ⟨fun hi => ⟨h.1, by omega⟩, fun hi => by omega⟩
  · simp only [false_iff, mem_shell]
    rintro ⟨hr, hd⟩
    exact h ⟨hr, by omega, by omega⟩

/-- A shifted block of shells; `offset = 1` gives the paper's radii
`2, ..., R + 1`. -/
def shellLabelFrom (G : SimpleGraph V) (v : V) (offset R : ℕ) (w : V) : Option (Fin R) :=
  if h : G.Reachable v w ∧ offset < G.dist v w ∧ G.dist v w ≤ offset + R
  then some ⟨G.dist v w - (offset + 1), by omega⟩ else none

@[simp] theorem shellLabelFrom_eq_some_iff (G : SimpleGraph V) (v w : V)
    (offset R : ℕ) (i : Fin R) :
    shellLabelFrom G v offset R w = some i ↔ w ∈ shell G v (offset + i.val + 1) := by
  unfold shellLabelFrom
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, mem_shell]
    exact ⟨fun hi => ⟨h.1, by omega⟩, fun hi => by omega⟩
  · simp only [false_iff, mem_shell]
    rintro ⟨hr, hd⟩
    exact h ⟨hr, by omega, by omega⟩

abbrev Inside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ ball G v r}
abbrev Shell (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∈ shell G v (r + 1)}
abbrev Outside (G : SimpleGraph V) (v : V) (r : ℕ) := {w : V // w ∉ ball G v (r + 1)}
abbrev SplitVertex (G : SimpleGraph V) (v : V) (r : ℕ) :=
  ZeroFreeness.Potts.Separator.Vertex (Inside G v r) (Shell G v r) (Outside G v r)

def unsplit (G : SimpleGraph V) (v : V) (r : ℕ) : SplitVertex G v r → V :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

def splitEquiv (G : SimpleGraph V) (v : V) (r : ℕ) : V ≃ SplitVertex G v r where
  toFun w := if hi : w ∈ ball G v r then Sum.inl ⟨w, hi⟩
    else if hb : w ∈ ball G v (r + 1) then Sum.inr (Sum.inl ⟨w, by
      rw [ball_succ_eq_union_shell, mem_union] at hb
      exact hb.resolve_left hi⟩)
    else Sum.inr (Sum.inr ⟨w, hb⟩)
  invFun := unsplit G v r
  left_inv w := by dsimp only; split_ifs <;> rfl
  right_inv z := by
    rcases z with i | s | o
    · simp [unsplit, i.property]
    · have hi : s.val ∉ ball G v r :=
        fun hs => disjoint_left.mp (shell_succ_disjoint_ball G v r) s.property hs
      have hb : s.val ∈ ball G v (r + 1) := by
        rw [ball_succ_eq_union_shell, mem_union]
        exact Or.inr s.property
      simp [unsplit, hi, hb]
    · have hi : o.val ∉ ball G v r := fun ho => o.property (ball_mono G v (by omega) ho)
      simp [unsplit, hi, o.property]

/-- Reindex the actual pinning data by its inside/shell/outside equivalence. -/
def splitPinning (I : PinningData V C) (v : V) (r : ℕ) : PinningData (SplitVertex I.graph v r) C where
  graph := I.graph.comap (unsplit I.graph v r)
  boundaryCount w := I.boundaryCount (unsplit I.graph v r w)

theorem splitPinning_separates (I : PinningData V C) (v : V) (r : ℕ) :
    ZeroFreeness.Potts.Separator.Separates (splitPinning I v r) := by
  intro u o
  change ¬ I.graph.Adj u.val o.val
  exact no_edge_inside_outside u.property o.property

end
end ZeroFreeness.BFS


end -- module ZeroFreeness.Potts.Geometry.BFSShells


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.ShellMarginals ===== -/
section
set_option autoImplicit true


/-!
# Hamming transport on actual shell marginals

A shell label assigns each vertex to at most one shell. Restricting a full
configuration gives an actual configuration on the shell vertex subtype.
The induced marginal distributions satisfy the shell-sum transportation bound
used in the Potts zero-free argument.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {V C ι : Type*} [Fintype V] [DecidableEq C] [DecidableEq ι]

/-- Vertices of a shell, represented as a subtype of the original vertex set. -/
abbrev ShellVertex (shellOf : V → Option ι) (i : ι) :=
  {v : V // shellOf v = some i}

/-- Restrict a full configuration to one shell. -/
def restrictToShell (shellOf : V → Option ι) (i : ι) (σ : V → C) :
    ShellVertex shellOf i → C := fun v => σ v.1

/-- Hamming distance after restriction is exactly the shell cost on the
original configuration space. -/
theorem ham_restrictToShell (shellOf : V → Option ι) (i : ι) (σ τ : V → C) :
    PottsCI.ham (restrictToShell shellOf i σ) (restrictToShell shellOf i τ) =
      shellHam shellOf i σ τ := by
  classical
  unfold PottsCI.ham PottsCI.hamCard
  rw [Finset.natCast_card_filter]
  change (∑ v : ShellVertex shellOf i, if σ v.1 ≠ τ v.1 then (1 : ℝ) else 0) = _
  have hsub := Finset.sum_subtype (p := fun v : V => shellOf v = some i) (F := inferInstance)
    (Finset.univ.filter fun v => shellOf v = some i)
    (fun v => by simp) (fun v : V => if σ v ≠ τ v then (1 : ℝ) else 0)
  rw [← hsub, Finset.sum_filter]
  unfold shellHam
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : σ v = τ v <;> simp [h]

variable [Fintype C] [DecidableEq V]

/-- The actual marginal law on configurations of one shell. -/
def shellMarginal (μ : FinDist (V → C)) (shellOf : V → Option ι) (i : ι) :
    FinDist (ShellVertex shellOf i → C) :=
  mapLaw μ (restrictToShell shellOf i)

/-- The transport distance between shell marginals is bounded by the
transport cost of the same shell coordinates on the full space. -/
theorem W_shellMarginal_le (μ ν : FinDist (V → C))
    (shellOf : V → Option ι) (i : ι) :
    W PottsCI.ham (shellMarginal μ shellOf i) (shellMarginal ν shellOf i) ≤
      W (shellHam shellOf i) μ ν := by
  calc
    W PottsCI.ham (shellMarginal μ shellOf i) (shellMarginal ν shellOf i) ≤
        W (fun σ τ => PottsCI.ham (restrictToShell shellOf i σ)
          (restrictToShell shellOf i τ)) μ ν :=
      W_mapLaw_le (restrictToShell shellOf i) (restrictToShell shellOf i)
        PottsCI.ham PottsCI.ham_nonneg
    _ = W (shellHam shellOf i) μ ν := by
      congr 1
      funext σ τ
      exact ham_restrictToShell shellOf i σ τ

variable [Fintype ι]

/-- The shell-sum inequality for actual marginal laws. The common full-space
coupling controls all disjoint shells before taking infima. -/
theorem sum_W_shellMarginal_le (μ ν : FinDist (V → C))
    (shellOf : V → Option ι) :
    (∑ i, W PottsCI.ham (shellMarginal μ shellOf i) (shellMarginal ν shellOf i)) ≤
      W PottsCI.ham μ ν := by
  calc
    (∑ i, W PottsCI.ham (shellMarginal μ shellOf i) (shellMarginal ν shellOf i)) ≤
        ∑ i, W (shellHam shellOf i) μ ν :=
      Finset.sum_le_sum fun i _ => W_shellMarginal_le μ ν shellOf i
    _ ≤ W PottsCI.ham μ ν :=
      sum_W_le_W (shellHam shellOf) PottsCI.ham
        (shellHam_nonneg shellOf) (sum_shellHam_le_ham shellOf)

/-- Coupling independence selects an actual shell marginal with Hamming
transport distance at most the CI budget divided by the number of shells. -/
theorem exists_low_W_shellMarginal [Nonempty ι]
    (μ ν : FinDist (V → C)) (shellOf : V → Option ι) {B : ℝ}
    (hCI : W PottsCI.ham μ ν ≤ B) :
    ∃ i, W PottsCI.ham (shellMarginal μ shellOf i) (shellMarginal ν shellOf i) ≤
      B / Fintype.card ι := by
  obtain ⟨i, hi⟩ := exists_low_hamming_shell μ ν shellOf hCI
  exact ⟨i, (W_shellMarginal_le μ ν shellOf i).trans hi⟩

end

end ZeroFreeness


end -- module ZeroFreeness.Coupling.Foundations.ShellMarginals


/-! ===== transplanted module ZeroFreeness.Potts.Geometry.BFSShellMarginals ===== -/
section
set_option autoImplicit true


/-! The shell-sum and low-cost-shell inequalities for the actual BFS spheres,
with laws on configurations of the sphere vertex subtype. -/
namespace ZeroFreeness.BFS
open Finset PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def restrictSphere (G : SimpleGraph V) (v : V) (r : ℕ) (σ : V → C) :
    {w : V // w ∈ shell G v r} → C := fun w => σ w.val

def sphereMarginal (μ : FinDist (V → C)) (G : SimpleGraph V) (v : V) (r : ℕ) :
    FinDist ({w : V // w ∈ shell G v r} → C) :=
  mapLaw μ (restrictSphere G v r)

omit [DecidableEq V] [Fintype C] in
lemma ham_restrictSphere (G : SimpleGraph V) (v : V) (offset R : ℕ) (i : Fin R)
    (σ τ : V → C) :
    ham (restrictSphere G v (offset + i.val + 1) σ)
      (restrictSphere G v (offset + i.val + 1) τ) =
      shellHam (shellLabelFrom G v offset R) i σ τ := by
  classical
  unfold ham hamCard
  rw [natCast_card_filter]
  change (∑ w : {w : V // w ∈ shell G v (offset + i.val + 1)},
    if σ w.val ≠ τ w.val then (1 : ℝ) else 0) = _
  trans ∑ w ∈ shell G v (offset + i.val + 1), if σ w ≠ τ w then (1 : ℝ) else 0
  · exact (sum_subtype (p := fun w : V => w ∈ shell G v (offset + i.val + 1))
      (shell G v (offset + i.val + 1)) (fun _ => Iff.rfl)
      (fun w : V => if σ w ≠ τ w then (1 : ℝ) else 0)).symm
  unfold shell shellHam
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  simp only [shellLabelFrom_eq_some_iff, mem_shell]
  by_cases h : σ w = τ w <;> simp [h]

theorem W_sphereMarginal_le (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) (offset R : ℕ) (i : Fin R) :
    W ham (sphereMarginal μ G v (offset + i.val + 1))
      (sphereMarginal ν G v (offset + i.val + 1)) ≤
      W (shellHam (shellLabelFrom G v offset R) i) μ ν := by
  calc
    _ ≤ W (fun σ τ => ham (restrictSphere G v (offset + i.val + 1) σ)
        (restrictSphere G v (offset + i.val + 1) τ)) μ ν :=
      W_mapLaw_le _ _ ham ham_nonneg
    _ = _ := by
      congr 1
      funext σ τ
      exact ham_restrictSphere G v offset R i σ τ

/-- The exact sphere marginals at any consecutive block of radii satisfy
one common full-configuration transportation budget. -/
theorem sum_W_sphereMarginal_le (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) (offset R : ℕ) :
    (∑ i : Fin R, W ham (sphereMarginal μ G v (offset + i.val + 1))
      (sphereMarginal ν G v (offset + i.val + 1))) ≤ W ham μ ν := by
  calc
    _ ≤ ∑ i : Fin R, W (shellHam (shellLabelFrom G v offset R) i) μ ν :=
      sum_le_sum fun i _ => W_sphereMarginal_le μ ν G v offset R i
    _ ≤ _ := sum_W_le_W (shellHam (shellLabelFrom G v offset R)) ham
      (shellHam_nonneg _) (sum_shellHam_le_ham _)

/-- The paper's low-cost shell lies at a genuine radius between `2` and
`R + 1`, inclusive. -/
theorem exists_low_W_sphereMarginal (μ ν : FinDist (V → C)) (G : SimpleGraph V)
    (v : V) {R : ℕ} (hR : 0 < R) {B : ℝ} (hCI : W ham μ ν ≤ B) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ R + 1 ∧
      W ham (sphereMarginal μ G v r) (sphereMarginal ν G v r) ≤ B / R := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨i, hi⟩ := exists_low_hamming_shell μ ν (shellLabelFrom G v 1 R) hCI
  refine ⟨1 + i.val + 1, by omega, by omega, ?_⟩
  exact (W_sphereMarginal_le μ ν G v 1 R i).trans (by simpa using hi)

end
end ZeroFreeness.BFS


end -- module ZeroFreeness.Potts.Geometry.BFSShellMarginals


/-! ===== transplanted module ZeroFreeness.Holant.Geometry ===== -/
section
set_option autoImplicit true


/-!
# Edge-interaction geometry for Holant

The interaction graph is the actual line graph of the input simple graph.
Its degree bound is proved from the two endpoint incidence sets.  The BFS
separator and shell transport estimates therefore apply to edge variables,
with no graph-size dependent assumptions.
-/

namespace ZeroFreeness.Holant

open Finset PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Holant edge interaction graph has exactly the usual line-graph
adjacency: distinct input edges sharing an endpoint. -/
abbrev interactionGraph (G : SimpleGraph V) := G.lineGraph

/-- Every neighboring edge is incident to one of the two root endpoints,
and the root edge itself is removed from both incidence sets. -/
theorem lineGraph_neighbor_image_subset (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) :
    ((G.lineGraph.neighborFinset ⟨s(u, v), huv⟩).image Subtype.val) ⊆
      (G.incidenceFinset u).erase s(u, v) ∪ (G.incidenceFinset v).erase s(u, v) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := mem_image.mp ha
  have hadj : G.lineGraph.Adj ⟨s(u, v), huv⟩ e := by simpa using he
  obtain ⟨hne, w, hw, hwe⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  have hne' : e.val ≠ s(u, v) := by
    intro h
    apply hne
    exact Subtype.ext h.symm
  have hw' : w = u ∨ w = v := by simpa using hw
  rcases hw' with rfl | rfl
  · apply mem_union.mpr <| Or.inl _
    exact mem_erase.mpr ⟨hne', (G.mem_incidenceFinset _ _).mpr
      ((G.edge_mem_incidenceSet_iff).mpr hwe)⟩
  · apply mem_union.mpr <| Or.inr _
    exact mem_erase.mpr ⟨hne', (G.mem_incidenceFinset _ _).mpr
      ((G.edge_mem_incidenceSet_iff).mpr hwe)⟩

/-- The exact maximum-degree bound for the edge interaction graph. -/
theorem lineGraph_degree_le (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (e : G.edgeSet) :
    G.lineGraph.degree e ≤ 2 * (Δ - 1) := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  have hu : s(u, v) ∈ G.incidenceFinset u := by
    simpa using (G.mk'_mem_incidenceSet_left_iff.mpr huv)
  have hv : s(u, v) ∈ G.incidenceFinset v := by
    simpa using (G.mk'_mem_incidenceSet_right_iff.mpr huv)
  calc
    G.lineGraph.degree ⟨s(u, v), huv⟩ =
        ((G.lineGraph.neighborFinset ⟨s(u, v), huv⟩).image Subtype.val).card := by
      rw [card_image_of_injective _ Subtype.val_injective]
      rfl
    _ ≤ ((G.incidenceFinset u).erase s(u, v) ∪
          (G.incidenceFinset v).erase s(u, v)).card :=
      card_le_card (lineGraph_neighbor_image_subset G huv)
    _ ≤ ((G.incidenceFinset u).erase s(u, v)).card +
          ((G.incidenceFinset v).erase s(u, v)).card := card_union_le _ _
    _ = (G.degree u - 1) + (G.degree v - 1) := by
      rw [card_erase_of_mem hu, card_erase_of_mem hv,
        G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree]
    _ ≤ 2 * (Δ - 1) := by have := hdeg u; have := hdeg v; omega

/-- An edge ball has uniformly bounded size at each fixed radius. -/
theorem edge_ball_card_le (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (e : G.edgeSet) (r : ℕ) :
    (BFS.ball G.lineGraph e r).card ≤ (2 * (Δ - 1) + 1) ^ r :=
  BFS.ball_card_le_pow G.lineGraph e r _ (lineGraph_degree_le G Δ hdeg)

theorem edge_ball_card_le_geom (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (e : G.edgeSet) (r : ℕ) :
    (BFS.ball G.lineGraph e r).card ≤
      ∑ k ∈ range (r + 1), (2 * (Δ - 1)) ^ k :=
  BFS.ball_card_le_geom G.lineGraph e r _ (lineGraph_degree_le G Δ hdeg)

/-- No original vertex can meet both an inside edge and an outside edge.
Thus no Holant factor straddles the two sides of the edge shell. -/
theorem no_vertex_inside_outside (G : SimpleGraph V) (e : G.edgeSet) (r : ℕ)
    {i o : G.edgeSet} (hi : i ∈ BFS.ball G.lineGraph e r)
    (ho : o ∉ BFS.ball G.lineGraph e (r + 1)) :
    ¬ ∃ v : V, v ∈ (i.val : Sym2 V) ∧ v ∈ (o.val : Sym2 V) := by
  intro h
  apply BFS.no_edge_inside_outside hi ho
  apply SimpleGraph.lineGraph_adj_iff_exists.mpr
  refine ⟨?_, h⟩
  intro hio
  subst o
  exact ho (BFS.ball_mono G.lineGraph e (by omega) hi)

/-- This includes the root factor itself, since the root edge is in every
nonnegative-radius inside ball. -/
theorem no_vertex_root_outside (G : SimpleGraph V) (e : G.edgeSet) (r : ℕ)
    {o : G.edgeSet} (ho : o ∉ BFS.ball G.lineGraph e (r + 1)) :
    ¬ ∃ v : V, v ∈ (e.val : Sym2 V) ∧ v ∈ (o.val : Sym2 V) :=
  no_vertex_inside_outside G e r (BFS.center_mem_ball G.lineGraph e r) ho

/-- If a shell is empty, the whole root edge-component is a bounded local
instance. Disconnected components never enter its ball. -/
theorem edge_component_card_of_empty_shell (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (e : G.edgeSet) (r : ℕ)
    (hs : BFS.shell G.lineGraph e (r + 1) = ∅) :
    (univ.filter fun w => G.lineGraph.Reachable e w).card ≤
      ∑ k ∈ range (r + 1), (2 * (Δ - 1)) ^ k :=
  by
    convert BFS.component_card_le_geom_of_shell_empty G.lineGraph e r (2 * (Δ - 1))
      (lineGraph_degree_le G Δ hdeg) hs

/-- Actual Boolean shell marginals share one common transportation budget. -/
theorem sum_W_edge_shell_le (G : SimpleGraph V) (e : G.edgeSet)
    (μ ν : FinDist (G.edgeSet → Bool)) (offset R : ℕ) :
    (∑ i : Fin R, W ham (BFS.sphereMarginal μ G.lineGraph e (offset + i.val + 1))
      (BFS.sphereMarginal ν G.lineGraph e (offset + i.val + 1))) ≤ W ham μ ν :=
  BFS.sum_W_sphereMarginal_le μ ν G.lineGraph e offset R

/-- A full edge CI estimate selects a genuine sphere at radius `1..R`
whose marginal transportation distance is at most the CI budget divided by R. -/
theorem exists_low_W_edge_shell (G : SimpleGraph V) (e : G.edgeSet)
    (μ ν : FinDist (G.edgeSet → Bool)) {R : ℕ} (hR : 0 < R) {C : ℝ}
    (hCI : W ham μ ν ≤ C) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
      W ham (BFS.sphereMarginal μ G.lineGraph e r)
        (BFS.sphereMarginal ν G.lineGraph e r) ≤ C / R := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨i, hi⟩ := exists_low_hamming_shell μ ν (BFS.shellLabelFrom G.lineGraph e 0 R) hCI
  refine ⟨0 + i.val + 1, by omega, by omega, ?_⟩
  have hW := BFS.W_sphereMarginal_le μ ν G.lineGraph e 0 R i
  simpa using hW.trans hi

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Geometry


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.CommonCoins ===== -/
section
set_option autoImplicit true


/-! Independent finite coins and their deterministic common-noise couplings. -/

namespace ZeroFreeness

attribute [local instance] Classical.propDecidable

open PottsCI PottsCI.FinDist
open scoped BigOperators
noncomputable section

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [Fintype B]

/-- The exact product law of finitely many finite probability distributions. -/
def productLaw (p : K → FinDist A) : FinDist (K → A) where
  w ω := ∏ k, (p k).w (ω k)
  nonneg ω := Finset.prod_nonneg fun k _ => (p k).nonneg (ω k)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [FinDist.sum_one, Finset.prod_const_one]

/-- Pushforward commutes with coordinatewise maps of independent variables. -/
theorem map_productLaw (p : K → FinDist A) (f : K → A → B) :
    mapLaw (productLaw p) (fun ω k => f k (ω k)) =
      productLaw (fun k => mapLaw (p k) (f k)) := by
  classical
  apply FinDist.ext
  funext y
  dsimp only [mapLaw, FinDist.bind, FinDist.pure, productLaw]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [mul_ite, mul_one, mul_zero, Fintype.prod_ite_zero, funext_iff]

/-- A Bernoulli law, including parameters zero and one. -/
def bernoulliLaw (t : ℝ) (ht : t ∈ Set.Icc 0 1) : FinDist Bool where
  w b := if b then t else 1 - t
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  sum_one := by simp

/-- Every physical constraint receives an independent common coin. -/
def commonCoinLaw (t : ℝ) (ht : t ∈ Set.Icc 0 1) : FinDist (K → Bool) :=
  productLaw (fun _ => bernoulliLaw t ht)

/-- Coupling from a single source of randomness, with exact marginals. -/
def commonNoiseCoupling {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]
    (p : FinDist S) (f : S → T) (g : S → U) :
    Coupling (mapLaw p f) (mapLaw p g) :=
  mapCoupling (Coupling.diag p) f g

theorem expectReal_mapLaw (p : FinDist A) (f : A → B) (g : B → ℝ) :
    expectReal (mapLaw p f) g = expectReal p (fun a => g (f a)) := by
  classical
  simp only [expectReal, mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

theorem mapLaw_comp {D : Type*} [Fintype D] (p : FinDist A) (f : A → B) (g : B → D) :
    mapLaw (mapLaw p f) g = mapLaw p (fun a => g (f a)) := by
  apply FinDist.ext
  funext d
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem mapLaw_bind {D : Type*} [Fintype D] (p : FinDist A)
    (f : A → B) (kernel : B → FinDist D) :
    (mapLaw p f).bind kernel = p.bind (fun a => kernel (f a)) := by
  apply FinDist.ext
  funext d
  exact expectReal_mapLaw p f (fun b => (kernel b).w d)

theorem expectReal_productLaw (p : K → FinDist A) (f : K → A → ℝ) :
    expectReal (productLaw p) (fun ω => ∏ k, f k (ω k)) =
      ∏ k, expectReal (p k) (f k) := by
  simp only [expectReal, productLaw, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem expectReal_product_coordinate (p : K → FinDist A) (k : K) (f : A → ℝ) :
    expectReal (productLaw p) (fun ω => f (ω k)) = expectReal (p k) f := by
  have h := expectReal_productLaw p (fun i a => if i = k then f a else 1)
  simpa [expectReal, Finset.prod_ite_eq, FinDist.sum_one] using h

theorem mapLaw_equiv_w (p : FinDist A) (e : A ≃ B) (b : B) :
    (mapLaw p e).w b = p.w (e.symm b) := by
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  have he (a : A) : b = e a ↔ a = e.symm b := by
    constructor
    · intro h
      exact (e.symm_apply_apply a).symm.trans (congrArg e.symm h.symm)
    · intro h
      simp [h]
  simp_rw [he, mul_ite, mul_one, mul_zero]
  simp

/-- Bit vectors and successful-coin subsets describe the same finite space. -/
def bitsEquivFinset : (K → Bool) ≃ Finset K where
  toFun ω := Finset.univ.filter (fun k => ω k = true)
  invFun s k := decide (k ∈ s)
  left_inv ω := by
    funext k
    simp
  right_inv s := by ext k; simp

theorem expected_successes_in (t : ℝ) (ht : t ∈ Set.Icc 0 1) (s : Finset K) :
    expectReal (commonCoinLaw t ht)
      (fun ω => ∑ k ∈ s, if ω k then (1 : ℝ) else 0) = s.card * t := by
  unfold expectReal
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (k : K) : (∑ ω : K → Bool, (commonCoinLaw t ht).w ω *
      (if ω k then (1 : ℝ) else 0)) = t := by
    have hm := expectReal_product_coordinate (fun _ : K => bernoulliLaw t ht) k
      (fun b : Bool => if b then (1 : ℝ) else 0)
    simpa [commonCoinLaw, expectReal, bernoulliLaw] using hm
  simp_rw [h]
  simp

end
end ZeroFreeness


end -- module ZeroFreeness.Coupling.Foundations.CommonCoins


/-! ===== transplanted module ZeroFreeness.Holant.CouplingTransport ===== -/
section
set_option autoImplicit true


/-!
# Hamming transport when reconstructing a deleted edge

Inserting the same edge into both configurations does not increase their
distance.  Inserting it on one side costs at most one.  Both facts are
proved for the finite transport infimum, so recursive bounds do not assume
the existence of optimal couplings.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section
attribute [local instance] Classical.propDecidable

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Hamming distance on selected-edge subsets. -/
def subsetHam (S T : Finset E) : ℝ :=
  ∑ e, if (e ∈ S ↔ e ∈ T) then 0 else 1

theorem subsetHam_nonneg (S T : Finset E) : 0 ≤ subsetHam S T := by
  unfold subsetHam
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> norm_num

@[simp] theorem subsetHam_self (S : Finset E) : subsetHam S S = 0 := by
  simp [subsetHam]

theorem subsetHam_comm (S T : Finset E) : subsetHam S T = subsetHam T S := by
  simp only [subsetHam, iff_comm]

theorem subsetHam_triangle (S T U : Finset E) :
    subsetHam S U ≤ subsetHam S T + subsetHam T U := by
  unfold subsetHam
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> by_cases hU : e ∈ U <;>
    simp [hS, hT, hU]

theorem subsetHam_le_card (S T : Finset E) : subsetHam S T ≤ Fintype.card E := by
  calc
    subsetHam S T ≤ ∑ _ : E, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs <;> norm_num
    _ = _ := by simp

/-- The subset cost is exactly the paper's Boolean-configuration Hamming cost. -/
theorem subsetHam_eq_ham (S T : Finset E) :
    subsetHam S T = ham (fun e => decide (e ∈ S)) (fun e => decide (e ∈ T)) := by
  unfold subsetHam ham hamCard
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp [hS, hT]

theorem subsetHam_insert_both_le (S T : Finset E) (e : E) :
    subsetHam (insert e S) (insert e T) ≤ subsetHam S T := by
  apply Finset.sum_le_sum
  intro a _
  by_cases h : a = e
  · subst a
    simp only [Finset.mem_insert_self, iff_self, ↓reduceIte]
    split_ifs <;> norm_num
  · simp [Finset.mem_insert, h]

theorem subsetHam_insert_left_le (S T : Finset E) (e : E) :
    subsetHam (insert e S) T ≤ 1 + subsetHam S T := by
  calc
    subsetHam (insert e S) T ≤
        ∑ a, ((if (a ∈ S ↔ a ∈ T) then 0 else 1) + if a = e then 1 else 0) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : a = e
      · subst a
        by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp [hS, hT]
      · simp [Finset.mem_insert, h]
    _ = 1 + subsetHam S T := by simp [Finset.sum_add_distrib, subsetHam, add_comm]

variable {S T : Type*} [Fintype S] [Fintype T]

theorem mapLaw_identity (μ : FinDist S) : mapLaw μ id = μ := by
  classical
  ext x
  simp [mapLaw, bind_w, FinDist.pure]

/-- Deterministic maps whose cost increases by at most `c` increase optimal
transport by at most the same additive constant. -/
theorem W_mapLaw_le_add (μ ν : FinDist S) (f g : S → T)
    (d : S → S → ℝ) (d' : T → T → ℝ) (hd' : ∀ x y, 0 ≤ d' x y)
    (c : ℝ) (hcost : ∀ x y, d' (f x) (g y) ≤ c + d x y) :
    W d' (mapLaw μ f) (mapLaw ν g) ≤ c + W d μ ν := by
  have h : W d' (mapLaw μ f) (mapLaw ν g) - c ≤ W d μ ν := by
    apply le_W
    intro π
    have hmap := W_le_cost hd' (mapCoupling π f g)
    rw [cost_mapCoupling] at hmap
    have hcost' := cost_le_cost π hcost
    have hsplit : π.cost (fun x y => c + d x y) = c + π.cost d := by
      unfold Coupling.cost
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [π.total_mass, one_mul]
    rw [hsplit] at hcost'
    linarith
  linarith

theorem W_insert_both_le (μ ν : FinDist (Finset E)) (e : E) :
    W subsetHam (mapLaw μ (fun S : Finset E => insert e S)) (mapLaw ν (fun S : Finset E => insert e S)) ≤
      W subsetHam μ ν := by
  simpa using W_mapLaw_le_add μ ν (fun S : Finset E => insert e S) (fun S : Finset E => insert e S)
    subsetHam subsetHam subsetHam_nonneg 0
    (fun S T => by simpa using subsetHam_insert_both_le S T e)

theorem W_insert_left_le (μ ν : FinDist (Finset E)) (e : E) :
    W subsetHam (mapLaw μ (fun S : Finset E => insert e S)) ν ≤ 1 + W subsetHam μ ν := by
  have h := W_mapLaw_le_add μ ν (fun S : Finset E => insert e S) id
    subsetHam subsetHam subsetHam_nonneg 1
    (fun S T => subsetHam_insert_left_le S T e)
  simpa only [mapLaw_identity] using h

/-- Transposition of the finite coupling matrix. -/
def transposeCoupling {μ ν : FinDist S} (π : Coupling μ ν) : Coupling ν μ where
  w x y := π.w y x
  nonneg x y := π.nonneg y x
  sum_row := π.sum_col
  sum_col := π.sum_row

theorem W_comm (μ ν : FinDist S) (d : S → S → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (hsym : ∀ x y, d x y = d y x) :
    W d μ ν = W d ν μ := by
  have hle (μ ν : FinDist S) : W d μ ν ≤ W d ν μ := by
    apply le_W
    intro π
    have h := W_le_cost hd (transposeCoupling π)
    have heq : (transposeCoupling π).cost d = π.cost d := by
      unfold Coupling.cost transposeCoupling
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hsym]
    rwa [heq] at h
  exact le_antisymm (hle μ ν) (hle ν μ)

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingTransport


/-! ===== transplanted module ZeroFreeness.Holant.ShellSelection ===== -/
section
set_option autoImplicit true


/-!
# Actual shell separators and shell selection

Use a fixed ambient interaction graph and intersect its spheres with the
current free edge set. Empty current spheres are allowed.  Ambient separation
is inherited by every residual instance, and the local variable count stays
bounded by an ambient ball. Thus no metric reconstruction after deletion and
no assumed separator oracle are needed.
-/
namespace ZeroFreeness.Holant
open Finset PottsCI PottsCI.FinDist HolantCoupling
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every shared endpoint of distinct free edges is an ambient interaction. -/
def AmbientCompatible (H : NormalizedInstance V E) (Γ : SimpleGraph E) : Prop :=
  ∀ a ∈ H.edges, ∀ b ∈ H.edges, a ≠ b → ∀ v,
    H.incidence a v → H.incidence b v → Γ.Adj a b

def ambientInterior (H : NormalizedInstance V E) (Γ : SimpleGraph E) (e : E) (r : ℕ) :
    Finset E := (H.edges ∩ BFS.ball Γ e r).erase e

def ambientShell (H : NormalizedInstance V E) (Γ : SimpleGraph E) (e : E) (r : ℕ) :
    Finset E := H.edges ∩ BFS.shell Γ e (r + 1)

def ambientExterior (H : NormalizedInstance V E) (Γ : SimpleGraph E) (e : E) (r : ℕ) :
    Finset E := H.edges \ BFS.ball Γ e (r + 1)

@[simp] theorem mem_ambientInterior (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e a : E) (r : ℕ) : a ∈ ambientInterior H Γ e r ↔
      a ≠ e ∧ a ∈ H.edges ∧ a ∈ BFS.ball Γ e r := by simp [ambientInterior]

@[simp] theorem mem_ambientShell (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e a : E) (r : ℕ) : a ∈ ambientShell H Γ e r ↔
      a ∈ H.edges ∧ a ∈ BFS.shell Γ e (r + 1) := by simp [ambientShell]

@[simp] theorem mem_ambientExterior (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e a : E) (r : ℕ) : a ∈ ambientExterior H Γ e r ↔
      a ∈ H.edges ∧ a ∉ BFS.ball Γ e (r + 1) := by simp [ambientExterior]

theorem root_not_ambientShell (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (r : ℕ) : e ∉ ambientShell H Γ e r := by
  simp [ambientShell, BFS.mem_shell]

theorem root_not_ambientExterior (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (r : ℕ) : e ∉ ambientExterior H Γ e r := by
  simp [ambientExterior]

/-- The actual root separator, constructed from the ambient BFS sphere. -/
def ambientSeparator (H : NormalizedInstance V E) (Γ : SimpleGraph E) (e : E)
    (he : e ∈ H.edges) (hc : AmbientCompatible H Γ) (r : ℕ) : RootSeparator H e where
  interior := ambientInterior H Γ e r
  shell := ambientShell H Γ e r
  exterior := ambientExterior H Γ e r
  shell_interior := by
    apply disjoint_left.mpr
    intro a hs hi
    have hs' := ((mem_ambientShell H Γ e a r).1 hs).2
    have hi' := ((mem_ambientInterior H Γ e a r).1 hi).2.2
    exact disjoint_left.mp (BFS.shell_succ_disjoint_ball Γ e r) hs' hi'
  shell_exterior := by
    apply disjoint_left.mpr
    intro a hs ho
    have hs' := ((mem_ambientShell H Γ e a r).1 hs).2
    have ho' := ((mem_ambientExterior H Γ e a r).1 ho).2
    apply ho'
    have hsdata := BFS.mem_shell.mp hs'
    exact BFS.mem_ball.mpr ⟨hsdata.1, hsdata.2.le⟩
  interior_exterior := by
    apply disjoint_left.mpr
    intro a hi ho
    exact ((mem_ambientExterior H Γ e a r).1 ho).2
      (BFS.ball_mono Γ e (by omega) ((mem_ambientInterior H Γ e a r).1 hi).2.2)
  cover := by
    ext a
    by_cases hae : a = e
    · subst a
      simp
    · simp only [mem_union, mem_ambientShell, mem_ambientInterior,
        mem_ambientExterior, mem_erase, BFS.ball_succ_eq_union_shell,
        mem_union]
      tauto
  separated := by
    intro v a ha b hb hai hbi
    have hi := ((mem_ambientInterior H Γ e a r).1 ha).2.2
    have ho := ((mem_ambientExterior H Γ e b r).1 hb).2
    have hab : a ≠ b := by
      intro h
      subst b
      exact ho (BFS.ball_mono Γ e (by omega) hi)
    exact BFS.no_edge_inside_outside hi ho
      (hc a ((mem_ambientInterior H Γ e a r).1 ha).2.1
        b ((mem_ambientExterior H Γ e b r).1 hb).1 hab v hai hbi)
  root_exterior := by
    intro v hv hev
    obtain ⟨b, hb, hbi⟩ := hv
    have ho := ((mem_ambientExterior H Γ e b r).1 hb).2
    have heb : e ≠ b := by
      intro h
      subst b
      exact ho (BFS.center_mem_ball Γ e (r + 1))
    exact BFS.no_edge_inside_outside (BFS.center_mem_ball Γ e r) ho
      (hc e he b ((mem_ambientExterior H Γ e b r).1 hb).1 heb v hev hbi)

/-- All local inside-plus-shell edges lie in the same bounded ambient ball. -/
theorem ambient_local_subset_ball (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (r : ℕ) : ambientShell H Γ e r ∪ ambientInterior H Γ e r ⊆
      BFS.ball Γ e (r + 1) := by
  intro a ha
  rcases mem_union.mp ha with hs | hi
  · have hsdata := BFS.mem_shell.mp ((mem_ambientShell H Γ e a r).1 hs).2
    exact BFS.mem_ball.mpr ⟨hsdata.1, hsdata.2.le⟩
  · exact BFS.ball_mono Γ e (by omega) ((mem_ambientInterior H Γ e a r).1 hi).2.2

theorem ambient_local_card_le (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (r L D : ℕ) (hr : r < L) (hdeg : ∀ a, Γ.degree a ≤ D) :
    (ambientShell H Γ e r ∪ ambientInterior H Γ e r).card ≤ (D + 1) ^ L := by
  exact (card_le_card ((ambient_local_subset_ball H Γ e r).trans
    (BFS.ball_mono Γ e (by omega)))).trans (BFS.ball_card_le_pow Γ e L D hdeg)

theorem ambient_exterior_card_lt (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (he : e ∈ H.edges) (r : ℕ) :
    (ambientExterior H Γ e r).card < H.edges.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨sdiff_subset, ?_⟩
  intro h
  exact root_not_ambientExterior H Γ e r (h.symm ▸ he)

/-- Leaving one shell coordinate together with the exterior free is still
strictly smaller than the current instance, because its root is omitted. -/
theorem ambient_bridge_card_lt (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (he : e ∈ H.edges) (r : ℕ) {a : E} (ha : a ∈ ambientShell H Γ e r) :
    (insert a (ambientExterior H Γ e r)).card < H.edges.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨insert_subset ((mem_ambientShell H Γ e a r).1 ha).1 sdiff_subset, ?_⟩
  intro h
  have hm : e ∈ insert a (ambientExterior H Γ e r) := h.symm ▸ he
  rcases mem_insert.mp hm with hea | heo
  · subst a
    exact root_not_ambientShell H Γ e r ha
  · exact root_not_ambientExterior H Γ e r heo

theorem ambient_shells_disjoint (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (ambientShell H Γ e r) (ambientShell H Γ e s) :=
  (BFS.shells_disjoint Γ e (by omega : r + 1 ≠ s + 1)).mono
    inter_subset_right inter_subset_right

/-- Sum of projected subset-Hamming costs over disjoint edge sets. -/
theorem sum_subsetHam_inter_le {ι : Type*} [Fintype ι]
    (shells : ι → Finset E) (hdisj : ∀ i j, i ≠ j → Disjoint (shells i) (shells j))
    (A B : Finset E) :
    (∑ i, subsetHam (A ∩ shells i) (B ∩ shells i)) ≤ subsetHam A B := by
  classical
  unfold subsetHam
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have hcount : (∑ i, if e ∈ shells i then (1 : ℝ) else 0) ≤ 1 := by
    have hcard : (univ.filter fun i => e ∈ shells i).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact disjoint_left.mp (hdisj i j hij) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [sum_boole]
    exact_mod_cast hcard
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
  · simp [Finset.mem_inter, hA, hB]
  · simpa [Finset.mem_inter, hA, hB] using hcount
  · simpa [Finset.mem_inter, hA, hB] using hcount
  · simp [Finset.mem_inter, hA, hB]

/-- A shell projection of an actual subset law. -/
def subsetShellLaw (μ : FinDist (Finset E)) (S : Finset E) : FinDist (Finset E) :=
  mapLaw μ (fun A => A ∩ S)

theorem W_subsetShellLaw_le (μ ν : FinDist (Finset E)) (S : Finset E) :
    W subsetHam (subsetShellLaw μ S) (subsetShellLaw ν S) ≤
      W (fun A B => subsetHam (A ∩ S) (B ∩ S)) μ ν :=
  W_mapLaw_le _ _ subsetHam subsetHam_nonneg

/-- The projected real Gibbs laws have one shared shell budget. This is
stated for arbitrary laws, so it applies also on zero-activity faces. -/
theorem sum_W_subsetShellLaw_le {ι : Type*} [Fintype ι]
    (μ ν : FinDist (Finset E)) (shells : ι → Finset E)
    (hdisj : ∀ i j, i ≠ j → Disjoint (shells i) (shells j)) :
    (∑ i, W subsetHam (subsetShellLaw μ (shells i)) (subsetShellLaw ν (shells i))) ≤
      W subsetHam μ ν := by
  calc
    _ ≤ ∑ i, W (fun A B => subsetHam (A ∩ shells i) (B ∩ shells i)) μ ν :=
      sum_le_sum (fun i _ => W_subsetShellLaw_le μ ν (shells i))
    _ ≤ W subsetHam μ ν :=
      ZeroFreeness.sum_W_le_W _ _ (fun _ _ _ => subsetHam_nonneg _ _)
        (sum_subsetHam_inter_le shells hdisj)

/-- Select one of the actual current-edge spheres of ambient radii `1..L`. -/
theorem exists_low_ambient_shell (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (μ ν : FinDist (Finset E)) {L : ℕ} (hL : 0 < L) {C : ℝ}
    (hCI : W subsetHam μ ν ≤ C) :
    ∃ r : ℕ, r < L ∧
      W subsetHam (subsetShellLaw μ (ambientShell H Γ e r))
        (subsetShellLaw ν (ambientShell H Γ e r)) ≤ C / L := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let shells : Fin L → Finset E := fun i => ambientShell H Γ e i.val
  have hdisj : ∀ i j, i ≠ j → Disjoint (shells i) (shells j) := by
    intro i j hij
    exact ambient_shells_disjoint H Γ e (by intro h; exact hij (Fin.ext h))
  obtain ⟨i, hi⟩ := ZeroFreeness.exists_low_W_shell
    (μ := μ) (ν := ν) (fun i A B => subsetHam (A ∩ shells i) (B ∩ shells i)) subsetHam
    (fun _ _ _ => subsetHam_nonneg _ _) (sum_subsetHam_inter_le shells hdisj) hCI
  refine ⟨i.val, i.isLt, ?_⟩
  exact (W_subsetShellLaw_le μ ν (shells i)).trans (by simpa using hi)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ShellSelection


/-! ===== transplanted module ZeroFreeness.Holant.AmbientGraph ===== -/
section
set_option autoImplicit true


/-! The fixed ambient interaction graph on the same unordered-edge type as
the polynomial. Nonedges are isolated, and restricting to actual graph edges
recovers the usual line graph. Every residual free-edge set inherits its
compatibility and degree bound. -/
namespace ZeroFreeness.Holant
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The original line graph, with isolated nonedges added to preserve the
ambient `Sym2 V` edge type through every deletion and residual pinning. -/
def ambientLineGraph (G : SimpleGraph V) : SimpleGraph (Sym2 V) where
  Adj a b := a ∈ G.edgeFinset ∧ b ∈ G.edgeFinset ∧ a ≠ b ∧
    ∃ v, v ∈ a ∧ v ∈ b
  symm.symm a b h := by
    obtain ⟨ha, hb, hn, v, hva, hvb⟩ := h
    exact ⟨hb, ha, Ne.symm hn, v, hvb, hva⟩

@[simp] theorem ambientLineGraph_adj (G : SimpleGraph V) (a b : Sym2 V) :
    (ambientLineGraph G).Adj a b ↔ a ∈ G.edgeFinset ∧ b ∈ G.edgeFinset ∧
      a ≠ b ∧ ∃ v, v ∈ a ∧ v ∈ b := Iff.rfl

/-- On genuine input edges this is exactly Mathlib's line-graph relation. -/
theorem ambientLineGraph_adj_iff_lineGraph (G : SimpleGraph V) (a b : G.edgeSet) :
    (ambientLineGraph G).Adj a.val b.val ↔ G.lineGraph.Adj a b := by
  rw [ambientLineGraph_adj, SimpleGraph.lineGraph_adj_iff_exists]
  simp [Subtype.ext_iff]

theorem ambientLineGraph_degree_nonedge (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∉ G.edgeFinset) : (ambientLineGraph G).degree e = 0 := by
  change ((ambientLineGraph G).neighborFinset e).card = 0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h : (ambientLineGraph G).Adj e a := by simpa using ha
  exact he h.1

theorem ambientLineGraph_degree_le (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (e : Sym2 V) :
    (ambientLineGraph G).degree e ≤ 2 * (Δ - 1) := by
  by_cases he : e ∈ G.edgeFinset
  · rcases e with ⟨u, v⟩
    have huv : G.Adj u v := by simpa using he
    have hu : s(u, v) ∈ G.incidenceFinset u := by
      simpa using G.mk'_mem_incidenceSet_left_iff.mpr huv
    have hv : s(u, v) ∈ G.incidenceFinset v := by
      simpa using G.mk'_mem_incidenceSet_right_iff.mpr huv
    have hsub : (ambientLineGraph G).neighborFinset s(u, v) ⊆
        (G.incidenceFinset u).erase s(u, v) ∪ (G.incidenceFinset v).erase s(u, v) := by
      intro a ha
      have hadj : (ambientLineGraph G).Adj s(u, v) a := by simpa using ha
      obtain ⟨_, hae, hne, w, hw, hwa⟩ := hadj
      have hw' : w = u ∨ w = v := by simpa using hw
      rcases hw' with rfl | rfl
      · apply mem_union.mpr (Or.inl _)
        refine mem_erase.mpr ⟨Ne.symm hne, ?_⟩
        exact (G.mem_incidenceFinset _ _).mpr ⟨by simpa using hae, hwa⟩
      · apply mem_union.mpr (Or.inr _)
        refine mem_erase.mpr ⟨Ne.symm hne, ?_⟩
        exact (G.mem_incidenceFinset _ _).mpr ⟨by simpa using hae, hwa⟩
    calc
      (ambientLineGraph G).degree s(u, v) =
          ((ambientLineGraph G).neighborFinset s(u, v)).card := rfl
      _ ≤ ((G.incidenceFinset u).erase s(u, v) ∪
            (G.incidenceFinset v).erase s(u, v)).card := card_le_card hsub
      _ ≤ ((G.incidenceFinset u).erase s(u, v)).card +
            ((G.incidenceFinset v).erase s(u, v)).card := card_union_le _ _
      _ = (G.degree u - 1) + (G.degree v - 1) := by
        rw [card_erase_of_mem hu, card_erase_of_mem hv,
          G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree]
      _ ≤ 2 * (Δ - 1) := by have := hΔ u; have := hΔ v; omega
  · rw [ambientLineGraph_degree_nonedge G e he]
    exact Nat.zero_le _

/-- Compatibility is inherited by every normalized residual whose free
edges are a subset of the original graph edges. -/
theorem ambientLineGraph_compatible (G : SimpleGraph V)
    (H : NormalizedInstance V (Sym2 V)) (hinc : H.incidence = graphIncidence)
    (hE : H.edges ⊆ G.edgeFinset) : AmbientCompatible H (ambientLineGraph G) := by
  intro a ha b hb hne v hai hbi
  exact ⟨hE ha, hE hb, hne, v, by simpa [hinc, graphIncidence] using hai,
    by simpa [hinc, graphIncidence] using hbi⟩

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.AmbientGraph


/-! ===== transplanted module ZeroFreeness.Holant.ShellCostSelection ===== -/
section
set_option autoImplicit true


/-! Select a sphere for the pulled-back subset-Hamming transportation cost;
this form feeds directly into the typed feasible-shell marginal comparison. -/
namespace ZeroFreeness.Holant
open Finset PottsCI PottsCI.FinDist HolantCoupling
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem exists_low_ambient_shell_cost (H : NormalizedInstance V E) (Γ : SimpleGraph E)
    (e : E) (μ ν : FinDist (Finset E)) {L : ℕ} (hL : 0 < L) {C : ℝ}
    (hCI : W subsetHam μ ν ≤ C) :
    ∃ r : ℕ, r < L ∧
      W (fun A B => subsetHam (A ∩ ambientShell H Γ e r)
        (B ∩ ambientShell H Γ e r)) μ ν ≤ C / L := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let shells : Fin L → Finset E := fun i => ambientShell H Γ e i.val
  have hdisj : ∀ i j, i ≠ j → Disjoint (shells i) (shells j) := by
    intro i j hij
    exact ambient_shells_disjoint H Γ e (by intro h; exact hij (Fin.ext h))
  obtain ⟨i, hi⟩ := ZeroFreeness.exists_low_W_shell
    (μ := μ) (ν := ν) (fun i A B => subsetHam (A ∩ shells i) (B ∩ shells i)) subsetHam
    (fun _ _ _ => subsetHam_nonneg _ _) (sum_subsetHam_inter_le shells hdisj) hCI
  exact ⟨i.val, i.isLt, by simpa using hi⟩

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ShellCostSelection


/-! ===== transplanted module ZeroFreeness.Holant.CouplingDeletion ===== -/
section
set_option autoImplicit true


/-!
# Edge deletion and reconstruction of Holant Gibbs laws

Deleting an edge leaves both child laws on the same ambient powerset.
The one-child is lifted by inserting the fixed edge.  The formulas below
are identities of actual finite distributions, not conditional-law assumptions.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem mapLaw_insert_apply (μ : FinDist (Finset E)) (e : E)
    (hsupport : ∀ S, e ∈ S → μ.w S = 0) (S : Finset E) :
    (mapLaw μ (fun S : Finset E => insert e S)).w S =
      if e ∈ S then μ.w (S.erase e) else 0 := by
  simp only [mapLaw, bind_w, FinDist.pure]
  by_cases hS : e ∈ S
  · rw [if_pos hS, Finset.sum_eq_single (S.erase e)]
    · simp [Finset.insert_erase hS]
    · intro T _ hT
      by_cases heT : e ∈ T
      · simp [hsupport T heT]
      · have hne : S ≠ insert e T := by
          intro heq
          have ht : S.erase e = T := by rw [heq, Finset.erase_insert heT]
          exact hT ht.symm
        simp [hne]
    · simp
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro T _
    have hne : S ≠ insert e T := by
      intro h
      exact hS (h ▸ Finset.mem_insert_self e T)
    simp [hne]

theorem gibbs_no_edge (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (e : E) (he : e ∉ edges) (S : Finset E) (hS : e ∈ S) :
    (gibbs inc edges f x hf hf0 hx).w S = 0 := by
  rw [gibbs_apply]
  have hsub : ¬S ⊆ edges := fun h => he (h hS)
  simp [restrictedWeight, hsub]

theorem edgeShift_nonneg (inc : E → V → Prop) (f : V → ℕ → ℝ) (e : E)
    (hf : ∀ v k, 0 ≤ f v k) : ∀ v k, 0 ≤ shiftedSignature inc f e v k := by
  intro v k
  exact hf _ _

theorem edgeShift_zero_pos (inc : E → V → Prop) (f : V → ℕ → ℝ) (e : E)
    (hf0 : ∀ v, 0 < f v 0) (hf1 : ∀ v, inc e v → 0 < f v 1) :
    ∀ v, 0 < shiftedSignature inc f e v 0 := by
  intro v
  by_cases h : inc e v
  · simpa [shiftedSignature, h] using hf1 v h
  · simpa [shiftedSignature, h] using hf0 v

/-- Splitting the actual weight by whether the distinguished edge is
selected.  The selected branch is exactly the shifted residual weight. -/
theorem restrictedWeight_deletion (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges) (S : Finset E) :
    restrictedWeight inc edges f x S = restrictedWeight inc (edges.erase e) f x S +
      x e * (if e ∈ S then
        restrictedWeight inc (edges.erase e) (shiftedSignature inc f e) x (S.erase e)
        else 0) := by
  by_cases hS : e ∈ S
  · have hnot : ¬S ⊆ edges.erase e := fun h => Finset.notMem_erase e edges (h hS)
    have hsub : S ⊆ edges ↔ S.erase e ⊆ edges.erase e := by
      constructor
      · exact Finset.erase_subset_erase e
      · intro h a ha
        by_cases hae : a = e
        · simpa [hae] using he
        · exact Finset.mem_of_mem_erase (h (Finset.mem_erase.mpr ⟨hae, ha⟩))
    simp only [if_pos hS, restrictedWeight, if_neg hnot, zero_add]
    by_cases h : S ⊆ edges
    · rw [if_pos h, if_pos (hsub.mp h)]
      conv_lhs => rw [← Finset.insert_erase hS]
      exact weight_insert inc f x e (S.erase e) (Finset.notMem_erase e S)
    · rw [if_neg h, if_neg (mt hsub.mpr h), mul_zero]
  · have hsub : S ⊆ edges.erase e ↔ S ⊆ edges := by
      constructor
      · exact fun h => h.trans (Finset.erase_subset _ _)
      · intro h a ha
        exact Finset.mem_erase.mpr ⟨fun hae => hS (hae ▸ ha), h ha⟩
    simp [hS, restrictedWeight, hsub]

/-- The exact probability of selecting the deleted edge. -/
def occupiedProbability (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) : ℝ :=
  x e * partition inc (edges.erase e) (shiftedSignature inc f e) x /
    partition inc edges f x

theorem occupiedProbability_nonneg (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hf1 : ∀ v, inc e v → 0 < f v 1) (hx : ∀ a ∈ edges, 0 ≤ x a) :
    0 ≤ occupiedProbability inc edges f x e := by
  apply div_nonneg
  · exact mul_nonneg (hx e he)
      (partition_pos inc (edges.erase e) _ x (edgeShift_nonneg inc f e hf)
        (edgeShift_zero_pos inc f e hf0 hf1) (fun a ha => hx a (Finset.mem_of_mem_erase ha))).le
  · exact (partition_pos inc edges f x hf hf0 hx).le

theorem occupiedProbability_complement (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges)
    (hZ : partition inc edges f x ≠ 0) :
    1 - occupiedProbability inc edges f x e =
      partition inc (edges.erase e) f x / partition inc edges f x := by
  unfold occupiedProbability
  apply (eq_div_iff hZ).2
  field_simp
  linarith [partition_deletion inc edges f x e he]

theorem occupiedProbability_le_one (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hx : ∀ a ∈ edges, 0 ≤ x a) :
    occupiedProbability inc edges f x e ≤ 1 := by
  have hZ := partition_pos inc edges f x hf hf0 hx
  have hZ₀ := partition_pos inc (edges.erase e) f x hf hf0
    (fun a ha => hx a (Finset.mem_of_mem_erase ha))
  have h := occupiedProbability_complement inc edges f x e he hZ.ne'
  have hnonneg : 0 ≤ 1 - occupiedProbability inc edges f x e := by
    rw [h]
    exact div_nonneg hZ₀.le hZ.le
  linarith

/-- Exact Bernoulli reconstruction of a surviving pair of children.  Zero
activity is allowed: the coefficient of the one-child is then zero. -/
theorem gibbs_deletion_mix (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hf1 : ∀ v, inc e v → 0 < f v 1) (hx : ∀ a ∈ edges, 0 ≤ x a) :
    gibbs inc edges f x hf hf0 hx =
      (bernoulli (occupiedProbability inc edges f x e)
        (occupiedProbability_nonneg inc edges f x e he hf hf0 hf1 hx)
        (occupiedProbability_le_one inc edges f x e he hf hf0 hx)).bind
        (fun b => if b then
          mapLaw (gibbs inc (edges.erase e) (shiftedSignature inc f e) x
            (edgeShift_nonneg inc f e hf) (edgeShift_zero_pos inc f e hf0 hf1)
            (fun a ha => hx a (Finset.mem_of_mem_erase ha))) (fun S : Finset E => insert e S)
          else gibbs inc (edges.erase e) f x hf hf0
            (fun a ha => hx a (Finset.mem_of_mem_erase ha))) := by
  have hZ := partition_pos inc edges f x hf hf0 hx
  have hZ₀ := partition_pos inc (edges.erase e) f x hf hf0
    (fun a ha => hx a (Finset.mem_of_mem_erase ha))
  have hZ₁ := partition_pos inc (edges.erase e) (shiftedSignature inc f e) x
    (edgeShift_nonneg inc f e hf) (edgeShift_zero_pos inc f e hf0 hf1)
    (fun a ha => hx a (Finset.mem_of_mem_erase ha))
  ext S
  simp only [bind_w, bernoulli, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte]
  rw [mapLaw_insert_apply _ e
    (gibbs_no_edge inc (edges.erase e) _ x _ _ _ e (Finset.notMem_erase e edges))]
  simp only [gibbs_apply]
  rw [occupiedProbability_complement inc edges f x e he hZ.ne']
  unfold occupiedProbability
  have hw := restrictedWeight_deletion inc edges f x e he S
  by_cases hS : e ∈ S
  · simp only [if_pos hS] at hw ⊢
    field_simp
    nlinarith [hw]
  · simp only [if_neg hS] at hw ⊢
    field_simp
    nlinarith [hw]

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingDeletion


/-! ===== transplanted module ZeroFreeness.Holant.CouplingInstance ===== -/
section
set_option autoImplicit true


/-!
# Signature shifts and edge marginals for recursive Holant comparison
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A shift of a log-concave signature is again a log-concave signature.
Keeping the old arity as a harmless upper bound avoids truncation before
the shift; the value function is the exact original tail. -/
def shifted (f : Signature) (hf : 0 < f.value 1) : Signature where
  arity := f.arity
  value k := f.value (k + 1)
  nonneg k := f.nonneg _
  outside k hk := f.outside _ (by omega)
  zero_pos := hf
  support_interval hij hjk hi hk :=
    f.support_interval (by omega) (by omega) hi hk
  log_concave k _ := by
    have h := f.ratio_cross_le (k := k + 1) (l := k + 2) (by omega)
    simpa only [Nat.add_assoc, Nat.reduceAdd, pow_two] using h

@[simp] theorem shifted_value (f : Signature) (hf : 0 < f.value 1) (k : ℕ) :
    (shifted f hf).value k = f.value (k + 1) := rfl

/-- Shift just one vertex of a signature family. -/
def shiftFamily (f : V → Signature) (v : V) (hf1 : 0 < (f v).value 1) :
    V → Signature :=
  fun w => if h : w = v then shifted (f w) (by simpa only [h] using hf1) else f w

@[simp] theorem shiftFamily_arity (f : V → Signature) (v : V)
    (hf1 : 0 < (f v).value 1) (w : V) :
    (shiftFamily f v hf1 w).arity = (f w).arity := by
  by_cases h : w = v <;> simp [shiftFamily, shifted, h]

theorem shiftFamily_value (f : V → Signature) (v : V) (hf1 : 0 < (f v).value 1) :
    (fun w => (shiftFamily f v hf1 w).value) = shiftVertex (fun w => (f w).value) v := by
  funext w k
  by_cases h : w = v <;> simp [shiftFamily, shiftVertex, h]

@[simp] theorem shiftFamily_at (f : V → Signature) (v : V) (hf1 : 0 < (f v).value 1)
    (k : ℕ) : (shiftFamily f v hf1 v).value k = (f v).value (k + 1) := by
  simp [shiftFamily]

theorem shiftFamily_away (f : V → Signature) (v w : V)
    (hf1 : 0 < (f v).value 1) (hw : w ≠ v) : shiftFamily f v hf1 w = f w := by
  simp [shiftFamily, hw]

theorem shiftFamily_ratio_bound (f : V → Signature) (v : V)
    (hf1 : 0 < (f v).value 1) (A : ℝ)
    (hA : ∀ w k, (f w).value (k + 1) ≤ A * (f w).value k) :
    ∀ w k, (shiftFamily f v hf1 w).value (k + 1) ≤
      A * (shiftFamily f v hf1 w).value k := by
  intro w k
  by_cases h : w = v
  · subst w
    simpa only [shiftFamily_at] using hA v (k + 1)
  · simpa only [shiftFamily_away f v w hf1 h] using hA w k

/-- A first-ratio bound controls all successive ratios, including zero tails. -/
theorem all_ratios_le_of_first (f : Signature) (A : ℝ)
    (hA : f.value 1 ≤ A * f.value 0) (k : ℕ) :
    f.value (k + 1) ≤ A * f.value k := by
  have hcross := f.ratio_cross_le (k := 0) (l := k) (Nat.zero_le _)
  have hmul := mul_le_mul_of_nonneg_right hA (f.nonneg k)
  apply (mul_le_mul_iff_left₀ f.zero_pos).mp
  nlinarith

/-- Gibbs law specialized to the signature structure. -/
def signatureGibbs (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e) : FinDist (Finset E) :=
  gibbs inc edges (fun v => (f v).value) x
    (fun v => (f v).nonneg) (fun v => (f v).zero_pos) hx

theorem signatureGibbs_shift (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (v : V) (hf1 : 0 < (f v).value 1) :
    signatureGibbs inc edges (shiftFamily f v hf1) x hx =
      gibbs inc edges (shiftVertex (fun w => (f w).value) v) x
        (shiftVertex_nonneg _ v (fun w => (f w).nonneg))
        (shiftVertex_zero_pos _ v (fun w => (f w).zero_pos) hf1) hx := by
  unfold signatureGibbs
  congr 1
  exact shiftFamily_value f v hf1

/-- Selected-edge marginal on the ambient finite powerset. -/
def subsetMarginal (μ : FinDist (Finset E)) (e : E) : ℝ :=
  expectReal μ (fun S => if e ∈ S then 1 else 0)

theorem subsetMarginal_nonneg (μ : FinDist (Finset E)) (e : E) :
    0 ≤ subsetMarginal μ e := by
  apply Finset.sum_nonneg
  intro S _
  exact mul_nonneg (μ.nonneg S) (by dsimp; split_ifs <;> norm_num)

theorem subsetMarginal_le_one (μ : FinDist (Finset E)) (e : E) :
    subsetMarginal μ e ≤ 1 := by
  calc
    subsetMarginal μ e ≤ expectReal μ (fun _ => 1) := by
      apply expectReal_mono
      intro S
      split_ifs <;> norm_num
    _ = 1 := expectReal_const _ _

theorem expected_selectedDegree_eq_marginals (inc : E → V → Prop) (edges : Finset E)
    (μ : FinDist (Finset E)) (hsupport : ∀ S, ¬S ⊆ edges → μ.w S = 0) (v : V) :
    expectReal μ (fun S => (selectedDegree inc S v : ℝ)) =
      ∑ e ∈ edges.filter (fun e => inc e v), subsetMarginal μ e := by
  have hpoint (S : Finset E) : μ.w S * (selectedDegree inc S v : ℝ) =
      μ.w S * ∑ e ∈ edges.filter (fun e => inc e v), (if e ∈ S then 1 else 0 : ℝ) := by
    by_cases hS : S ⊆ edges
    · congr 1
      rw [Finset.sum_boole]
      unfold selectedDegree
      congr 1
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact ⟨⟨hS h.1, h.2⟩, h.1⟩
      · intro h
        exact ⟨h.2, h.1.2⟩
    · simp [hsupport S hS]
  unfold expectReal subsetMarginal
  simp_rw [hpoint, Finset.mul_sum]
  exact Finset.sum_comm

/-- Actual Holant Gibbs laws have an incident edge with the ordered marginal
needed by the recursive coupling. -/
theorem signatureGibbs_exists_ordered_edge (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (v : V) (hf1 : 0 < (f v).value 1)
    (hne : (edges.filter fun e => inc e v).Nonempty) :
    ∃ e ∈ edges.filter (fun e => inc e v),
      subsetMarginal (signatureGibbs inc edges (shiftFamily f v hf1) x hx) e ≤
        subsetMarginal (signatureGibbs inc edges f x hx) e := by
  have h := gibbs_shift_degree_le inc edges f x v hx hf1
  rw [← signatureGibbs_shift inc edges f x hx v hf1] at h
  change expectReal (signatureGibbs inc edges (shiftFamily f v hf1) x hx) _ ≤
    expectReal (signatureGibbs inc edges f x hx) _ at h
  have hs (g : V → Signature) (S : Finset E) (hS : ¬S ⊆ edges) :
      (signatureGibbs inc edges g x hx).w S = 0 := by
    simp [signatureGibbs, restrictedWeight, hS]
  rw [expected_selectedDegree_eq_marginals inc edges _ (hs (shiftFamily f v hf1)) v,
    expected_selectedDegree_eq_marginals inc edges _ (hs f) v] at h
  exact Finset.exists_le_of_sum_le hne h

/-- A two-endpoint edge shift equals the two successive vertex shifts. -/
theorem edgeShift_eq_two_shifts (inc : E → V → Prop) (f : V → ℕ → ℝ)
    (e : E) (u v : V) (huv : u ≠ v) (hinc : ∀ w, inc e w ↔ w = u ∨ w = v) :
    shiftedSignature inc f e = shiftVertex (shiftVertex f v) u := by
  funext w k
  by_cases hwu : w = u
  · subst w
    simp [shiftedSignature, shiftVertex, hinc, huv]
  · by_cases hwv : w = v
    · subst w
      simp [shiftedSignature, shiftVertex, hinc, Ne.symm huv]
    · simp [shiftedSignature, shiftVertex, hinc, hwu, hwv]

theorem shiftVertex_comm (f : V → ℕ → ℝ) (u v : V) :
    shiftVertex (shiftVertex f u) v = shiftVertex (shiftVertex f v) u := by
  funext w k
  by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [shiftVertex, hwu, hwv]

/-- Shift all signatures incident to an edge; feasibility supplies precisely
the positive initial values needed at those endpoints. -/
def edgeShiftFamily (inc : E → V → Prop) (f : V → Signature) (e : E)
    (hfirst : ∀ v, inc e v → 0 < (f v).value 1) : V → Signature :=
  fun v => if h : inc e v then shifted (f v) (hfirst v h) else f v

@[simp] theorem edgeShiftFamily_arity (inc : E → V → Prop) (f : V → Signature) (e : E)
    (hfirst : ∀ v, inc e v → 0 < (f v).value 1) (v : V) :
    (edgeShiftFamily inc f e hfirst v).arity = (f v).arity := by
  by_cases h : inc e v <;> simp [edgeShiftFamily, shifted, h]

theorem edgeShiftFamily_value (inc : E → V → Prop) (f : V → Signature) (e : E)
    (hfirst : ∀ v, inc e v → 0 < (f v).value 1) :
    (fun v => (edgeShiftFamily inc f e hfirst v).value) =
      shiftedSignature inc (fun v => (f v).value) e := by
  funext v k
  by_cases h : inc e v <;> simp [edgeShiftFamily, shiftedSignature, h]

theorem edgeShiftFamily_ratio_bound (inc : E → V → Prop) (f : V → Signature) (e : E)
    (hfirst : ∀ v, inc e v → 0 < (f v).value 1) (A : ℝ)
    (hA : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k) :
    ∀ v k, (edgeShiftFamily inc f e hfirst v).value (k + 1) ≤
      A * (edgeShiftFamily inc f e hfirst v).value k := by
  intro v k
  by_cases h : inc e v
  · simpa [edgeShiftFamily, h] using hA v (k + 1)
  · simpa [edgeShiftFamily, h] using hA v k

theorem signatureGibbs_edgeShift (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (e : E) (hfirst : ∀ v, inc e v → 0 < (f v).value 1) :
    signatureGibbs inc edges (edgeShiftFamily inc f e hfirst) x hx =
      gibbs inc edges (shiftedSignature inc (fun v => (f v).value) e) x
        (edgeShift_nonneg inc _ e (fun v => (f v).nonneg))
        (edgeShift_zero_pos inc _ e (fun v => (f v).zero_pos) hfirst) hx := by
  unfold signatureGibbs
  congr 1
  exact edgeShiftFamily_value inc f e hfirst

theorem signatureGibbs_edge_mix (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (e : E) (he : e ∈ edges) (hfirst : ∀ v, inc e v → 0 < (f v).value 1) :
    signatureGibbs inc edges f x hx =
      (bernoulli (occupiedProbability inc edges (fun v => (f v).value) x e)
        (occupiedProbability_nonneg inc edges _ x e he
          (fun v => (f v).nonneg) (fun v => (f v).zero_pos) hfirst hx)
        (occupiedProbability_le_one inc edges _ x e he
          (fun v => (f v).nonneg) (fun v => (f v).zero_pos) hx)).bind
        (fun b => if b then
          mapLaw (signatureGibbs inc (edges.erase e) (edgeShiftFamily inc f e hfirst) x
            (fun a ha => hx a (Finset.mem_of_mem_erase ha))) (fun S : Finset E => insert e S)
          else signatureGibbs inc (edges.erase e) f x
            (fun a ha => hx a (Finset.mem_of_mem_erase ha))) := by
  rw [signatureGibbs_edgeShift]
  exact gibbs_deletion_mix inc edges _ x e he
    (fun v => (f v).nonneg) (fun v => (f v).zero_pos) hfirst hx

theorem expectReal_bind {A B : Type*} [Fintype A] [Fintype B]
    (μ : FinDist A) (K : A → FinDist B) (h : B → ℝ) :
    expectReal (μ.bind K) h = ∑ a, μ.w a * expectReal (K a) h := by
  unfold expectReal
  simp only [bind_w, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

@[simp] theorem subsetMarginal_insert (μ : FinDist (Finset E)) (e : E) :
    subsetMarginal (mapLaw μ (fun S : Finset E => insert e S)) e = 1 := by
  unfold subsetMarginal
  rw [expectReal_mapLaw]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  exact expectReal_const _ _

theorem subsetMarginal_eq_zero_of_no_edge (μ : FinDist (Finset E)) (e : E)
    (hμ : ∀ S, e ∈ S → μ.w S = 0) : subsetMarginal μ e = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  by_cases h : e ∈ S <;> simp [h, hμ S]

theorem signatureGibbs_marginal_eq_occupiedProbability (inc : E → V → Prop)
    (edges : Finset E) (f : V → Signature) (x : E → ℝ)
    (hx : ∀ e ∈ edges, 0 ≤ x e) (e : E) (he : e ∈ edges)
    (hfirst : ∀ v, inc e v → 0 < (f v).value 1) :
    subsetMarginal (signatureGibbs inc edges f x hx) e =
      occupiedProbability inc edges (fun v => (f v).value) x e := by
  rw [signatureGibbs_edge_mix inc edges f x hx e he hfirst]
  unfold subsetMarginal
  rw [expectReal_bind]
  simp only [bernoulli, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [add_comm]
  change (1 - occupiedProbability inc edges (fun v => (f v).value) x e) *
      subsetMarginal (signatureGibbs inc (edges.erase e) f x _) e +
      occupiedProbability inc edges (fun v => (f v).value) x e *
      subsetMarginal (mapLaw (signatureGibbs inc (edges.erase e)
        (edgeShiftFamily inc f e hfirst) x _) (fun S : Finset E => insert e S)) e = _
  rw [subsetMarginal_insert]
  simp only [signatureGibbs]
  rw [subsetMarginal_eq_zero_of_no_edge _ e
    (gibbs_no_edge inc (edges.erase e) _ x _ _ _ e (Finset.notMem_erase e edges))]
  ring

theorem edgeShiftFamily_as_other_shift (inc : E → V → Prop) (f : V → Signature)
    (e : E) (u v : V) (huv : u ≠ v)
    (hinc : ∀ w, inc e w ↔ w = u ∨ w = v)
    (hs : ∀ w, inc e w → 0 < (f w).value 1)
    (hv : 0 < (f v).value 1)
    (hu : 0 < (shiftFamily f v hv u).value 1) :
    edgeShiftFamily inc f e hs = shiftFamily (shiftFamily f v hv) u hu := by
  funext w
  apply Signature.ext
  · simp only [edgeShiftFamily_arity, shiftFamily_arity]
  · funext k
    by_cases hwu : w = u
    · subst w
      simp [edgeShiftFamily, shiftFamily, shifted, hinc, huv]
    · by_cases hwv : w = v
      · subst w
        simp [edgeShiftFamily, shiftFamily, shifted, hinc, Ne.symm huv]
      · simp [edgeShiftFamily, shiftFamily, hinc, hwu, hwv]

theorem edgeShiftFamily_comm_shift (inc : E → V → Prop) (f : V → Signature)
    (e : E) (v : V) (hv : 0 < (f v).value 1)
    (hs : ∀ w, inc e w → 0 < (f w).value 1)
    (hs' : ∀ w, inc e w → 0 < (shiftFamily f v hv w).value 1)
    (hv' : 0 < (edgeShiftFamily inc f e hs v).value 1) :
    edgeShiftFamily inc (shiftFamily f v hv) e hs' =
      shiftFamily (edgeShiftFamily inc f e hs) v hv' := by
  funext w
  apply Signature.ext
  · simp only [edgeShiftFamily_arity, shiftFamily_arity]
  · funext k
    by_cases hwv : w = v
    · subst w
      by_cases hw : inc e v <;> simp [edgeShiftFamily, shiftFamily, hw]
    · by_cases hw : inc e w <;> simp [edgeShiftFamily, shiftFamily, hwv, hw]

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingInstance


/-! ===== transplanted module ZeroFreeness.Holant.CouplingZero ===== -/
section
set_option autoImplicit true


/-! A uniform lower bound on the probability that a prescribed set of
edges is zero. This is the stopping probability in the recursive Holant
coupling. It follows directly from the actual deletion recursion. -/
namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem shift_partition_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) {A : ℝ}
    (hA : 1 ≤ A) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, 0 ≤ x a)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : (Finset.univ.filter (inc e)).card ≤ 2) :
    partition inc edges (shiftedSignature inc f e) x ≤
      A ^ 2 * partition inc edges f x := by
  let c : V → ℝ := fun v => if inc e v then A else 1
  have hs : partition inc edges (shiftedSignature inc f e) x ≤
      partition inc edges (fun v k => c v * f v k) x := by
    apply partition_mono_signatures inc edges _ x _
    · intro v k
      exact hf v _
    · exact hx
    · intro v k _
      by_cases h : inc e v
      · simpa [shiftedSignature, c, h] using hratio v k
      · simp [shiftedSignature, c, h]
  rw [partition_scale] at hs
  have hc : (∏ v, c v) = A ^ (Finset.univ.filter (inc e)).card := by
    simp [c, ← Finset.prod_filter]
  rw [hc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hinc)
    (by unfold partition; exact Finset.sum_nonneg fun S hS =>
      weight_nonneg inc edges f x hf hx (Finset.mem_powerset.mp hS)))

theorem partition_le_single_delete (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges) {A R : ℝ}
    (hA : 1 ≤ A) (_hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : (Finset.univ.filter (inc e)).card ≤ 2) :
    partition inc edges f x ≤ (1 + A ^ 2 * R) * partition inc (edges.erase e) f x := by
  have hxe := hx e he
  have hx' : ∀ a ∈ edges.erase e, 0 ≤ x a := fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1
  have hz : 0 ≤ partition inc (edges.erase e) f x := by
    unfold partition
    exact Finset.sum_nonneg fun S hS =>
      weight_nonneg inc (edges.erase e) f x hf hx' (Finset.mem_powerset.mp hS)
  have hs := shift_partition_le inc (edges.erase e) f x e hA hf hx' hratio hinc
  have hmul := mul_le_mul_of_nonneg_left hs hxe.1
  have hRmul := mul_le_mul_of_nonneg_right hxe.2 (mul_nonneg (sq_nonneg A) hz)
  rw [partition_deletion inc edges f x e he]
  nlinarith

/-- The bound is uniform in the total number of edges. Only the number of
edges required to be zero enters its exponent. -/
theorem partition_le_delete_set (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card ≤ 2)
    (hJ : J ⊆ edges) :
    partition inc edges f x ≤ (1 + A ^ 2 * R) ^ J.card * partition inc (edges \ J) f x := by
  induction J using Finset.induction_on generalizing edges with
  | empty => simp
  | @insert e J he ih =>
    have heE : e ∈ edges := hJ (Finset.mem_insert_self e J)
    have hJE : J ⊆ edges.erase e := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨by intro hae; subst a; exact he ha,
        hJ (Finset.mem_insert_of_mem ha)⟩
    have hi := ih (edges.erase e)
      (fun a ha => hx a (Finset.mem_of_mem_erase ha))
      (fun a ha => hinc a (Finset.mem_of_mem_erase ha)) hJE
    have hs := partition_le_single_delete inc edges f x e heE hA hR hf hx hratio (hinc e heE)
    have hp : 0 ≤ 1 + A ^ 2 * R := by positivity
    have hm := mul_le_mul_of_nonneg_left hi hp
    have hd : edges.erase e \ J = edges \ insert e J := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    rw [hd] at hm
    rw [Finset.card_insert_of_notMem he, pow_succ]
    nlinarith

theorem delete_set_ratio_lower (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card ≤ 2)
    (hJ : J ⊆ edges) :
    ((1 + A ^ 2 * R) ^ J.card)⁻¹ ≤
      partition inc (edges \ J) f x / partition inc edges f x := by
  have hz := partition_pos inc edges f x hf hf0 (fun e he => (hx e he).1)
  have hp : 0 < (1 + A ^ 2 * R) ^ J.card := by positivity
  have hb := partition_le_delete_set inc edges J f x hA hR hf hx hratio hinc hJ
  apply (le_div_iff₀ hz).mpr
  exact (inv_mul_le_iff₀ hp).mpr hb

end
end ZeroFreeness.Holant

namespace ZeroFreeness.HolantCoupling
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Holant
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def zeroOn (μ : FinDist (Finset E)) (J : Finset E) : ℝ :=
  ∑ S, μ.w S * if Disjoint S J then 1 else 0

theorem zeroOn_bind {T : Type*} [Fintype T] (μ : FinDist T)
    (K : T → FinDist (Finset E)) (J : Finset E) :
    zeroOn (μ.bind K) J = ∑ t, μ.w t * zeroOn (K t) J := by
  simp only [zeroOn, FinDist.bind_w, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem zeroOn_insert (μ : FinDist (Finset E)) (J : Finset E)
    (e : E) (he : e ∈ J) : zeroOn (mapLaw μ (insert e)) J = 0 := by
  change expectReal (mapLaw μ (insert e)) (fun S => if Disjoint S J then 1 else 0) = 0
  rw [expectReal_mapLaw]
  have hd : ∀ S : Finset E, ¬ Disjoint (insert e S) J := by
    intro S h
    exact Finset.disjoint_left.mp h (Finset.mem_insert_self e S) he
  simp [hd]

theorem zeroOn_erase_of_absent (μ : FinDist (Finset E)) (J : Finset E)
    (e : E) (he : e ∈ J) (habs : ∀ S, e ∈ S → μ.w S = 0) :
    zeroOn μ J = zeroOn μ (J.erase e) := by
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : e ∈ S
  · simp [habs S hS]
  · have hd : Disjoint S J ↔ Disjoint S (J.erase e) := by
      conv_lhs => rw [← Finset.insert_erase he]
      simp [hS]
    simp [hd]

theorem zeroOn_bernoulli_delete (μ0 μ1 : FinDist (Finset E)) (J : Finset E)
    (e : E) (he : e ∈ J) (habs : ∀ S, e ∈ S → μ0.w S = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    zeroOn ((bernoulli p hp0 hp1).bind
      (fun b => if b then mapLaw μ1 (insert e) else μ0)) J =
      (1 - p) * zeroOn μ0 (J.erase e) := by
  rw [zeroOn_bind]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, bernoulli,
    zeroOn_insert μ1 J e he, mul_zero, zero_add]
  rw [zeroOn_erase_of_absent μ0 J e he habs]

theorem gibbs_zeroOn_eq_ratio (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e) :
    zeroOn (gibbs inc edges f x hf hf0 hx) J =
      partition inc (edges \ J) f x / partition inc edges f x := by
  unfold zeroOn
  simp only [gibbs_apply]
  rw [← sum_restrictedWeight inc (edges \ J) f x, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  unfold restrictedWeight
  by_cases hS : S ⊆ edges <;> by_cases hd : Disjoint S J <;>
    simp [hS, hd, Finset.subset_sdiff]

theorem gibbs_zeroOn_lower (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card ≤ 2)
    (hJ : J ⊆ edges) :
    ((1 + A ^ 2 * R) ^ J.card)⁻¹ ≤
      zeroOn (gibbs inc edges f x hf hf0 (fun e he => (hx e he).1)) J := by
  rw [gibbs_zeroOn_eq_ratio]
  exact delete_set_ratio_lower inc edges J f x hA hR hf hf0 hx hratio hinc hJ

end
end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingZero


/-! ===== transplanted module ZeroFreeness.Holant.CouplingBoundary ===== -/
section
set_option autoImplicit true


/-!
# Degenerate branches of the Holant recursive coupling

An isolated disagreeing vertex changes only a scalar.  An edge whose
selected child is structurally zero can be deleted without changing either
law.  These exact identities handle hard signature zeros in the recursion.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem normalizeWeights_eq_of_scale {S : Type*} [Fintype S]
    (a b : S → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hZa : 0 < ∑ s, a s) (hZb : 0 < ∑ s, b s) (c : ℝ) (hc : 0 < c)
    (hab : ∀ s, b s = c * a s) :
    normalizeWeights b hb hZb = normalizeWeights a ha hZa := by
  ext s
  simp only [normalizeWeights_apply, hab, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

theorem selectedDegree_eq_zero_of_isolated (inc : E → V → Prop) (edges : Finset E)
    (v : V) (hiso : edges.filter (fun e => inc e v) = ∅)
    (S : Finset E) (hS : S ⊆ edges) : selectedDegree inc S v = 0 := by
  unfold selectedDegree
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have h : e ∈ edges.filter (fun e => inc e v) := by
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  rw [hiso] at h
  exact Finset.notMem_empty _ h

theorem signatureGibbs_shift_isolated (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (v : V) (hf1 : 0 < (f v).value 1)
    (hiso : edges.filter (fun e => inc e v) = ∅) :
    signatureGibbs inc edges (shiftFamily f v hf1) x hx =
      signatureGibbs inc edges f x hx := by
  rw [signatureGibbs_shift]
  unfold signatureGibbs gibbs
  apply normalizeWeights_eq_of_scale _ _ _ _ _ _ ((f v).value 1 / (f v).value 0)
    (div_pos hf1 (f v).zero_pos)
  intro S
  rw [restrictedWeight_shift_factor, restrictedWeight_factor inc edges _ x v S]
  by_cases hS : S ⊆ edges
  · rw [selectedDegree_eq_zero_of_isolated inc edges v hiso S hS]
    simp only [zero_add]
    field_simp [(f v).zero_pos.ne']
  · simp [exteriorWeight, hS]

theorem restrictedWeight_dead_shift (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E)
    (hdead : ∃ v, inc e v ∧ ∀ k, f v (k + 1) = 0) (S : Finset E) :
    restrictedWeight inc edges (shiftedSignature inc f e) x S = 0 := by
  obtain ⟨v, hv, hf⟩ := hdead
  have hprod : signatureWeight inc (shiftedSignature inc f e) S = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [shiftedSignature, hv, hf]
  simp [restrictedWeight, weight, hprod]

/-- A structurally impossible selected child can be deleted exactly. -/
theorem gibbs_delete_dead (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, 0 < f v 0)
    (hx : ∀ a ∈ edges, 0 ≤ x a)
    (hdead : ∃ v, inc e v ∧ ∀ k, f v (k + 1) = 0) :
    gibbs inc edges f x hf hf0 hx =
      gibbs inc (edges.erase e) f x hf hf0
        (fun a ha => hx a (Finset.mem_of_mem_erase ha)) := by
  have hZ : partition inc edges f x = partition inc (edges.erase e) f x := by
    rw [partition_deletion inc edges f x e he,
      shifted_partition_zero inc (edges.erase e) f x e hdead, mul_zero, add_zero]
  ext S
  simp only [gibbs_apply, hZ]
  congr 1
  have h := restrictedWeight_deletion inc edges f x e he S
  simpa only [restrictedWeight_dead_shift inc (edges.erase e) f x e hdead,
    ite_self, mul_zero, add_zero] using h

theorem signatureGibbs_delete_dead (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ a ∈ edges, 0 ≤ x a)
    (e : E) (he : e ∈ edges) (u : V) (hu : inc e u) (hdead : (f u).value 1 = 0) :
    signatureGibbs inc edges f x hx =
      signatureGibbs inc (edges.erase e) f x
        (fun a ha => hx a (Finset.mem_of_mem_erase ha)) :=
  gibbs_delete_dead inc edges _ x e he (fun v => (f v).nonneg)
    (fun v => (f v).zero_pos) hx
    ⟨u, hu, fun k => (f u).zero_of_zero_le hdead (by omega)⟩

@[simp] theorem zeroOn_empty (μ : FinDist (Finset E)) : zeroOn μ ∅ = 1 := by
  simp [zeroOn, μ.sum_one]

theorem incident_erase (inc : E → V → Prop) (edges : Finset E) (e : E) (v : V) :
    (edges.erase e).filter (fun a => inc a v) = (edges.filter (fun a => inc a v)).erase e := by
  ext a
  simp [and_assoc]

theorem signatureGibbs_zeroOn_erase (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ a ∈ edges, 0 ≤ x a)
    (e : E) (v : V) (he : e ∈ edges.filter (fun a => inc a v)) :
    zeroOn (signatureGibbs inc (edges.erase e) f x
      (fun a ha => hx a (Finset.mem_of_mem_erase ha))) (edges.filter (fun a => inc a v)) =
      zeroOn (signatureGibbs inc (edges.erase e) f x
        (fun a ha => hx a (Finset.mem_of_mem_erase ha)))
        ((edges.erase e).filter (fun a => inc a v)) := by
  rw [incident_erase]
  exact zeroOn_erase_of_absent _ _ e he
    (gibbs_no_edge inc (edges.erase e) _ x _ _ _ e (Finset.notMem_erase e edges))

/-- The exact all-zero probability retained by the `00` recursion branch. -/
theorem signatureGibbs_zeroOn_edge_mix (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (hx : ∀ a ∈ edges, 0 ≤ x a)
    (e : E) (v : V) (he : e ∈ edges.filter (fun a => inc a v))
    (hfirst : ∀ w, inc e w → 0 < (f w).value 1) :
    zeroOn (signatureGibbs inc edges f x hx) (edges.filter (fun a => inc a v)) =
      (1 - occupiedProbability inc edges (fun w => (f w).value) x e) *
        zeroOn (signatureGibbs inc (edges.erase e) f x
          (fun a ha => hx a (Finset.mem_of_mem_erase ha)))
          ((edges.erase e).filter (fun a => inc a v)) := by
  rw [signatureGibbs_edge_mix inc edges f x hx e (Finset.mem_filter.mp he).1 hfirst]
  simp only [signatureGibbs]
  rw [zeroOn_bernoulli_delete _ _ _ e he
    (gibbs_no_edge inc (edges.erase e) _ x _ _ _ e (Finset.notMem_erase e edges)),
    incident_erase]

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingBoundary


/-! ===== transplanted module ZeroFreeness.Holant.CouplingSharpZero ===== -/
section
set_option autoImplicit true


/-! The exact two-endpoint incidence condition removes the auxiliary
restriction `A ≥ 1` in the stopping-probability estimate. -/
namespace ZeroFreeness.HolantCoupling.Sharp
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.Holant
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem shift_partition_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) {A : ℝ}
    (_hA : 0 ≤ A) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, 0 ≤ x a)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : (Finset.univ.filter (inc e)).card = 2) :
    partition inc edges (shiftedSignature inc f e) x ≤
      A ^ 2 * partition inc edges f x := by
  let c : V → ℝ := fun v => if inc e v then A else 1
  have hs : partition inc edges (shiftedSignature inc f e) x ≤
      partition inc edges (fun v k => c v * f v k) x := by
    apply partition_mono_signatures inc edges _ x _
    · intro v k
      exact hf v _
    · exact hx
    · intro v k _
      by_cases h : inc e v
      · simpa [shiftedSignature, c, h] using hratio v k
      · simp [shiftedSignature, c, h]
  rw [partition_scale] at hs
  have hc : (∏ v, c v) = A ^ (Finset.univ.filter (inc e)).card := by
    simp [c, ← Finset.prod_filter]
  rw [hc] at hs
  simpa only [hinc] using hs

theorem partition_le_single_delete (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E) (he : e ∈ edges) {A R : ℝ}
    (hA : 0 ≤ A) (_hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : (Finset.univ.filter (inc e)).card = 2) :
    partition inc edges f x ≤ (1 + A ^ 2 * R) * partition inc (edges.erase e) f x := by
  have hxe := hx e he
  have hx' : ∀ a ∈ edges.erase e, 0 ≤ x a := fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1
  have hz : 0 ≤ partition inc (edges.erase e) f x := by
    unfold partition
    exact Finset.sum_nonneg fun S hS =>
      weight_nonneg inc (edges.erase e) f x hf hx' (Finset.mem_powerset.mp hS)
  have hs := shift_partition_le inc (edges.erase e) f x e hA hf hx' hratio hinc
  have hmul := mul_le_mul_of_nonneg_left hs hxe.1
  have hRmul := mul_le_mul_of_nonneg_right hxe.2 (mul_nonneg (sq_nonneg A) hz)
  rw [partition_deletion inc edges f x e he]
  nlinarith

/-- The bound is uniform in the total number of edges. Only the number of
edges required to be zero enters its exponent. -/
theorem partition_le_delete_set (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card = 2)
    (hJ : J ⊆ edges) :
    partition inc edges f x ≤ (1 + A ^ 2 * R) ^ J.card * partition inc (edges \ J) f x := by
  induction J using Finset.induction_on generalizing edges with
  | empty => simp
  | @insert e J he ih =>
    have heE : e ∈ edges := hJ (Finset.mem_insert_self e J)
    have hJE : J ⊆ edges.erase e := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨by intro hae; subst a; exact he ha,
        hJ (Finset.mem_insert_of_mem ha)⟩
    have hi := ih (edges.erase e)
      (fun a ha => hx a (Finset.mem_of_mem_erase ha))
      (fun a ha => hinc a (Finset.mem_of_mem_erase ha)) hJE
    have hs := partition_le_single_delete inc edges f x e heE hA hR hf hx hratio (hinc e heE)
    have hp : 0 ≤ 1 + A ^ 2 * R := by positivity
    have hm := mul_le_mul_of_nonneg_left hi hp
    have hd : edges.erase e \ J = edges \ insert e J := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    rw [hd] at hm
    rw [Finset.card_insert_of_notMem he, pow_succ]
    nlinarith

theorem delete_set_ratio_lower (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card = 2)
    (hJ : J ⊆ edges) :
    ((1 + A ^ 2 * R) ^ J.card)⁻¹ ≤
      partition inc (edges \ J) f x / partition inc edges f x := by
  have hz := partition_pos inc edges f x hf hf0 (fun e he => (hx e he).1)
  have hp : 0 < (1 + A ^ 2 * R) ^ J.card := by positivity
  have hb := partition_le_delete_set inc edges J f x hA hR hf hx hratio hinc hJ
  apply (le_div_iff₀ hz).mpr
  exact (inv_mul_le_iff₀ hp).mpr hb


variable [DecidableEq V] [Fintype E]

theorem gibbs_zeroOn_lower (inc : E → V → Prop) (edges J : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ a ∈ edges, x a ∈ Set.Icc 0 R)
    (hratio : ∀ v k, f v (k + 1) ≤ A * f v k)
    (hinc : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card = 2)
    (hJ : J ⊆ edges) :
    ((1 + A ^ 2 * R) ^ J.card)⁻¹ ≤
      zeroOn (gibbs inc edges f x hf hf0 (fun e he => (hx e he).1)) J := by
  rw [gibbs_zeroOn_eq_ratio]
  exact delete_set_ratio_lower inc edges J f x hA hR hf hf0 hx hratio hinc hJ

end
end ZeroFreeness.HolantCoupling.Sharp


end -- module ZeroFreeness.Holant.CouplingSharpZero


/-! ===== transplanted module ZeroFreeness.Holant.CouplingRecursion ===== -/
section
set_option autoImplicit true


/-!
# Recursive endpoint comparison for actual Holant Gibbs distributions
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every current edge has two distinct endpoints. -/
def TwoEndpoints (inc : E → V → Prop) (edges : Finset E) : Prop :=
  ∀ e ∈ edges, ∃ u v, u ≠ v ∧ ∀ w, inc e w ↔ w = u ∨ w = v

theorem TwoEndpoints.mono {inc : E → V → Prop} {edges edges' : Finset E}
    (h : TwoEndpoints inc edges) (hsub : edges' ⊆ edges) : TwoEndpoints inc edges' :=
  fun e he => h e (hsub he)

theorem TwoEndpoints.card_eq_two {inc : E → V → Prop} {edges : Finset E}
    (h : TwoEndpoints inc edges) (e : E) (he : e ∈ edges) :
    (Finset.univ.filter (inc e)).card = 2 := by
  obtain ⟨u, v, huv, hinc⟩ := h e he
  have heq : Finset.univ.filter (inc e) = {u, v} := by
    ext w
    simp [hinc]
  simp [heq, huv]

theorem TwoEndpoints.card_le_two {inc : E → V → Prop} {edges : Finset E}
    (h : TwoEndpoints inc edges) (e : E) (he : e ∈ edges) :
    (Finset.univ.filter (inc e)).card ≤ 2 := (h.card_eq_two e he).le

theorem TwoEndpoints.other {inc : E → V → Prop} {edges : Finset E}
    (h : TwoEndpoints inc edges) (e : E) (he : e ∈ edges) (v : V) (hv : inc e v) :
    ∃ u, u ≠ v ∧ ∀ w, inc e w ↔ w = u ∨ w = v := by
  obtain ⟨a, b, hab, hinc⟩ := h e he
  rcases (hinc v).mp hv with hva | hvb
  · subst v
    exact ⟨b, hab.symm, fun w => by rw [hinc]; tauto⟩
  · subst v
    exact ⟨a, hab, hinc⟩

def comparisonP (A R : ℝ) (Δ : ℕ) : ℝ := (1 + A ^ 2 * R) ^ Δ

theorem comparisonP_pos {A R : ℝ} (hR : 0 ≤ R) (Δ : ℕ) :
    0 < comparisonP A R Δ := by unfold comparisonP; positivity

theorem signatureGibbs_root_zero_lower (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) {A R : ℝ} (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hx : ∀ e ∈ edges, x e ∈ Set.Icc 0 R)
    (hratio : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k)
    (hpair : TwoEndpoints inc edges) (hdegree : ∀ v, selectedDegree inc edges v ≤ Δ)
    (v : V) :
    1 / comparisonP A R Δ ≤
      zeroOn (signatureGibbs inc edges f x (fun e he => (hx e he).1))
        (edges.filter fun e => inc e v) := by
  have hlocal := Sharp.gibbs_zeroOn_lower inc edges (edges.filter fun e => inc e v)
    (fun v => (f v).value) x hA hR (fun v => (f v).nonneg)
    (fun v => (f v).zero_pos) hx hratio hpair.card_eq_two (Finset.filter_subset _ _)
  have hbase : 1 ≤ 1 + A ^ 2 * R := by nlinarith [mul_nonneg (sq_nonneg A) hR]
  have hp : 0 < (1 + A ^ 2 * R) ^ (edges.filter fun e => inc e v).card := by positivity
  have hpow : (1 + A ^ 2 * R) ^ (edges.filter fun e => inc e v).card ≤
      comparisonP A R Δ := pow_le_pow_right₀ hbase (hdegree v)
  exact (one_div_le_one_div_of_le hp hpow).trans (by simpa [one_div, signatureGibbs] using hlocal)

/-- The strengthened endpoint bound carries the probability of terminating
without a disagreement.  Strong induction is on the actual current edge set. -/
theorem endpoint_strong (inc : E → V → Prop) (A R : ℝ) (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∀ (edges : Finset E) (f : V → Signature) (x : E → ℝ)
      (hx : ∀ e ∈ edges, x e ∈ Set.Icc 0 R)
      (_hratio : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k)
      (_hpair : TwoEndpoints inc edges)
      (_hdegree : ∀ v, selectedDegree inc edges v ≤ Δ)
      (v : V) (hv : 0 < (f v).value 1),
      W subsetHam
          (signatureGibbs inc edges f x (fun e he => (hx e he).1))
          (signatureGibbs inc edges (shiftFamily f v hv) x (fun e he => (hx e he).1)) ≤
        comparisonP A R Δ *
          (1 - zeroOn (signatureGibbs inc edges f x (fun e he => (hx e he).1))
            (edges.filter fun e => inc e v)) := by
  intro edges
  refine Finset.strongInductionOn edges ?_
  intro edges ih f x hx hratio hpair hdegree v hv
  let hx0 : ∀ e ∈ edges, 0 ≤ x e := fun e he => (hx e he).1
  let P := comparisonP A R Δ
  have hP : 0 < P := comparisonP_pos hR Δ
  by_cases hiso : edges.filter (fun e => inc e v) = ∅
  · rw [signatureGibbs_shift_isolated inc edges f x _ v hv hiso]
    simp [W_self subsetHam_nonneg subsetHam_self, hiso]
  obtain ⟨e, heI, horder⟩ := signatureGibbs_exists_ordered_edge inc edges f x hx0 v hv
    (Finset.nonempty_iff_ne_empty.mpr hiso)
  have he : e ∈ edges := (Finset.mem_filter.mp heI).1
  have hev : inc e v := (Finset.mem_filter.mp heI).2
  obtain ⟨u, huv, hinc⟩ := hpair.other e he v hev
  have heu : inc e u := (hinc u).mpr (Or.inl rfl)
  let edges' := edges.erase e
  let hx' : ∀ a ∈ edges', x a ∈ Set.Icc 0 R :=
    fun a ha => hx a (Finset.mem_of_mem_erase ha)
  let hx0' : ∀ a ∈ edges', 0 ≤ x a := fun a ha => (hx' a ha).1
  have hproper : edges' ⊂ edges := Finset.erase_ssubset he
  have hpair' : TwoEndpoints inc edges' := hpair.mono (Finset.erase_subset _ _)
  have hdegree' : ∀ w, selectedDegree inc edges' w ≤ Δ :=
    fun w => (selectedDegree_mono inc (Finset.erase_subset _ _) w).trans (hdegree w)
  have ihStrong (g : V → Signature)
      (hg : ∀ w k, (g w).value (k + 1) ≤ A * (g w).value k)
      (w : V) (hw : 0 < (g w).value 1) :
      W subsetHam (signatureGibbs inc edges' g x hx0')
        (signatureGibbs inc edges' (shiftFamily g w hw) x hx0') ≤
        P * (1 - zeroOn (signatureGibbs inc edges' g x hx0')
          (edges'.filter fun e => inc e w)) :=
    ih edges' hproper g x hx' hg hpair' hdegree' w hw
  have ihBound (g : V → Signature)
      (hg : ∀ w k, (g w).value (k + 1) ≤ A * (g w).value k)
      (w : V) (hw : 0 < (g w).value 1) :
      W subsetHam (signatureGibbs inc edges' g x hx0')
        (signatureGibbs inc edges' (shiftFamily g w hw) x hx0') ≤ P - 1 :=
    root_zero_closes_bound hP
      (signatureGibbs_root_zero_lower inc edges' g x Δ hA hR hx' hg hpair' hdegree' w)
      (ihStrong g hg w hw)
  let fV := shiftFamily f v hv
  have hfV : ∀ w k, (fV w).value (k + 1) ≤ A * (fV w).value k :=
    shiftFamily_ratio_bound f v hv A hratio
  by_cases hu : 0 < (f u).value 1
  · have hfirst : ∀ w, inc e w → 0 < (f w).value 1 := by
      intro w hw
      rcases (hinc w).mp hw with rfl | rfl
      · exact hu
      · exact hv
    let fE := edgeShiftFamily inc f e hfirst
    have hfE : ∀ w k, (fE w).value (k + 1) ≤ A * (fE w).value k :=
      edgeShiftFamily_ratio_bound inc f e hfirst A hratio
    have huV : 0 < (fV u).value 1 := by
      simpa only [fV, shiftFamily_away f v u hv huv] using hu
    have hEeq : fE = shiftFamily fV u huV :=
      edgeShiftFamily_as_other_shift inc f e u v huv hinc hfirst hv huV
    let μ0 := signatureGibbs inc edges' f x hx0'
    let ν0 := signatureGibbs inc edges' fV x hx0'
    let μ1 := signatureGibbs inc edges' fE x hx0'
    let p := occupiedProbability inc edges (fun w => (f w).value) x e
    have hp0 : 0 ≤ p := occupiedProbability_nonneg inc edges _ x e he
      (fun w => (f w).nonneg) (fun w => (f w).zero_pos) hfirst hx0
    have hp1 : p ≤ 1 := occupiedProbability_le_one inc edges _ x e he
      (fun w => (f w).nonneg) (fun w => (f w).zero_pos) hx0
    let K : Bool → FinDist (Finset E) := fun b => if b then mapLaw μ1 (insert e) else μ0
    have hμmix : signatureGibbs inc edges f x hx0 = (bernoulli p hp0 hp1).bind K :=
      signatureGibbs_edge_mix inc edges f x hx0 e he hfirst
    have hz : zeroOn (signatureGibbs inc edges f x hx0) (edges.filter fun e => inc e v) =
        (1 - p) * zeroOn μ0 (edges'.filter fun e => inc e v) :=
      signatureGibbs_zeroOn_edge_mix inc edges f x hx0 e v heI hfirst
    have h00 : W subsetHam μ0 ν0 ≤ P * (1 - zeroOn μ0 (edges'.filter fun e => inc e v)) :=
      ihStrong f hratio v hv
    have h10base : W subsetHam μ1 ν0 ≤ P - 1 := by
      dsimp only [μ1, ν0]
      rw [hEeq, W_comm _ _ subsetHam subsetHam_nonneg subsetHam_comm]
      exact ihBound fV hfV u huV
    have h10 : W subsetHam (mapLaw μ1 (insert e)) ν0 ≤ 1 + (P - 1) :=
      (W_insert_left_le μ1 ν0 e).trans (by linarith)
    by_cases hv2 : 0 < (f v).value 2
    · have hfirst' : ∀ w, inc e w → 0 < (fV w).value 1 := by
        intro w hw
        rcases (hinc w).mp hw with rfl | rfl
        · exact huV
        · simpa only [fV, shiftFamily_at] using hv2
      let fVE := edgeShiftFamily inc fV e hfirst'
      let ν1 := signatureGibbs inc edges' fVE x hx0'
      let q := occupiedProbability inc edges (fun w => (fV w).value) x e
      have hq0 : 0 ≤ q := occupiedProbability_nonneg inc edges _ x e he
        (fun w => (fV w).nonneg) (fun w => (fV w).zero_pos) hfirst' hx0
      have hq1 : q ≤ 1 := occupiedProbability_le_one inc edges _ x e he
        (fun w => (fV w).nonneg) (fun w => (fV w).zero_pos) hx0
      have hqp : q ≤ p := by
        rw [signatureGibbs_marginal_eq_occupiedProbability inc edges fV x hx0 e he hfirst',
          signatureGibbs_marginal_eq_occupiedProbability inc edges f x hx0 e he hfirst] at horder
        exact horder
      let L : Bool → FinDist (Finset E) := fun b => if b then mapLaw ν1 (insert e) else ν0
      have hνmix : signatureGibbs inc edges fV x hx0 = (bernoulli q hq0 hq1).bind L :=
        signatureGibbs_edge_mix inc edges fV x hx0 e he hfirst'
      have hvE : 0 < (fE v).value 1 := by
        simpa [fE, edgeShiftFamily, hev] using hv2
      have hVEeq : fVE = shiftFamily fE v hvE :=
        edgeShiftFamily_comm_shift inc f e v hv hfirst hfirst' hvE
      have h11base : W subsetHam μ1 ν1 ≤ P - 1 := by
        dsimp only [μ1, ν1]
        rw [hVEeq]
        exact ihBound fE hfE v hvE
      have h11 : W subsetHam (mapLaw μ1 (insert e)) (mapLaw ν1 (insert e)) ≤ P - 1 :=
        (W_insert_both_le μ1 ν1 e).trans h11base
      have hW : W subsetHam (signatureGibbs inc edges f x hx0)
          (signatureGibbs inc edges fV x hx0) ≤
          (1 - p) * W subsetHam μ0 ν0 +
            q * W subsetHam (mapLaw μ1 (insert e)) (mapLaw ν1 (insert e)) +
            (p - q) * W subsetHam (mapLaw μ1 (insert e)) ν0 := by
        rw [hμmix, hνmix]
        exact three_branch_W_le hq0 hqp hp1 subsetHam_nonneg K L
      exact hW.trans (recursive_cost_step hq0 hqp hp1 hz h00 h11 h10)
    · have hv2zero : (f v).value 2 = 0 := le_antisymm (le_of_not_gt hv2) ((f v).nonneg 2)
      have hfVdead : (fV v).value 1 = 0 := by simpa only [fV, shiftFamily_at] using hv2zero
      have hνdel : signatureGibbs inc edges fV x hx0 = ν0 :=
        signatureGibbs_delete_dead inc edges fV x hx0 e he v hev hfVdead
      let L : Bool → FinDist (Finset E) := fun _ => ν0
      have hνmix : ν0 = (bernoulli 0 (by norm_num) (by norm_num)).bind L := by
        ext S
        simp [bind_w, bernoulli, L]
      have hW : W subsetHam (signatureGibbs inc edges f x hx0) ν0 ≤
          (1 - p) * W subsetHam μ0 ν0 + p * W subsetHam (mapLaw μ1 (insert e)) ν0 := by
        conv_lhs => rw [hμmix, hνmix]
        simpa [K, L] using three_branch_W_le (q := 0) (by norm_num) hp0 hp1 subsetHam_nonneg K L
      have hstep : (1 - p) * W subsetHam μ0 ν0 +
          p * W subsetHam (mapLaw μ1 (insert e)) ν0 ≤
            P * (1 - zeroOn (signatureGibbs inc edges f x hx0) (edges.filter fun e => inc e v)) := by
        simpa using recursive_cost_step (q := 0) (c₁ := P - 1)
          (by norm_num) hp0 hp1 hz h00 le_rfl h10
      change W subsetHam (signatureGibbs inc edges f x hx0)
        (signatureGibbs inc edges fV x hx0) ≤ _
      rw [hνdel]
      exact hW.trans hstep
  · have hzero : (f u).value 1 = 0 := le_antisymm (le_of_not_gt hu) ((f u).nonneg 1)
    have hzeroV : (fV u).value 1 = 0 := by
      simpa only [fV, shiftFamily_away f v u hv huv] using hzero
    have hμdel := signatureGibbs_delete_dead inc edges f x hx0 e he u heu hzero
    have hνdel := signatureGibbs_delete_dead inc edges fV x hx0 e he u heu hzeroV
    change W subsetHam (signatureGibbs inc edges f x hx0)
      (signatureGibbs inc edges fV x hx0) ≤ _
    rw [hμdel, hνdel, signatureGibbs_zeroOn_erase inc edges f x hx0 e v heI]
    exact ihStrong f hratio v hv

/-- Uniform single-endpoint coupling independence, for actual finite Gibbs
laws and arbitrary nonnegative activities in the prescribed box. -/
theorem endpoint_W_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (A R : ℝ) (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hx : ∀ e ∈ edges, x e ∈ Set.Icc 0 R)
    (hratio : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k)
    (hpair : TwoEndpoints inc edges) (hdegree : ∀ v, selectedDegree inc edges v ≤ Δ)
    (v : V) (hv : 0 < (f v).value 1) :
    W subsetHam (signatureGibbs inc edges f x (fun e he => (hx e he).1))
      (signatureGibbs inc edges (shiftFamily f v hv) x (fun e he => (hx e he).1)) ≤
      comparisonP A R Δ - 1 :=
  root_zero_closes_bound (comparisonP_pos hR Δ)
    (signatureGibbs_root_zero_lower inc edges f x Δ hA hR hx hratio hpair hdegree v)
    (endpoint_strong inc A R Δ hA hR edges f x hx hratio hpair hdegree v hv)

/-- Applying the two endpoint comparisons successively gives exactly the
paper's constant, without any positive lower activity bound. -/
theorem two_endpoint_W_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (A R : ℝ) (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hx : ∀ e ∈ edges, x e ∈ Set.Icc 0 R)
    (hratio : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k)
    (hpair : TwoEndpoints inc edges) (hdegree : ∀ v, selectedDegree inc edges v ≤ Δ)
    (u v : V) (hv : 0 < (f v).value 1)
    (hu : 0 < (shiftFamily f v hv u).value 1) :
    W subsetHam (signatureGibbs inc edges f x (fun e he => (hx e he).1))
      (signatureGibbs inc edges (shiftFamily (shiftFamily f v hv) u hu) x
        (fun e he => (hx e he).1)) ≤ 2 * (comparisonP A R Δ - 1) := by
  have hleft := endpoint_W_le inc edges f x A R Δ hA hR hx hratio hpair hdegree v hv
  have hright := endpoint_W_le inc edges (shiftFamily f v hv) x A R Δ hA hR hx
    (shiftFamily_ratio_bound f v hv A hratio) hpair hdegree u hu
  have htri := W_triangle subsetHam_nonneg subsetHam_nonneg subsetHam_nonneg
    subsetHam_triangle
    (signatureGibbs inc edges f x (fun e he => (hx e he).1))
    (signatureGibbs inc edges (shiftFamily f v hv) x (fun e he => (hx e he).1))
    (signatureGibbs inc edges (shiftFamily (shiftFamily f v hv) u hu) x
      (fun e he => (hx e he).1))
  linarith

/-- The two actual deleted-edge Gibbs children satisfy the residual Holant
coupling bound.  Their state space contains only the remaining selected
edges; insertion of the conditioned edge is not charged. -/
theorem edge_child_W_le (inc : E → V → Prop) (edges : Finset E)
    (f : V → Signature) (x : E → ℝ) (A R : ℝ) (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hx : ∀ e ∈ edges, x e ∈ Set.Icc 0 R)
    (hratio : ∀ v k, (f v).value (k + 1) ≤ A * (f v).value k)
    (hpair : TwoEndpoints inc edges) (hdegree : ∀ v, selectedDegree inc edges v ≤ Δ)
    (e : E) (he : e ∈ edges) (hfirst : ∀ v, inc e v → 0 < (f v).value 1) :
    W subsetHam
      (signatureGibbs inc (edges.erase e) f x (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1))
      (signatureGibbs inc (edges.erase e) (edgeShiftFamily inc f e hfirst) x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1)) ≤
      2 * (comparisonP A R Δ - 1) := by
  obtain ⟨u, v, huv, hinc⟩ := hpair e he
  have hv : 0 < (f v).value 1 := hfirst v ((hinc v).mpr (Or.inr rfl))
  have hu : 0 < (shiftFamily f v hv u).value 1 := by
    rw [shiftFamily_away f v u hv huv]
    exact hfirst u ((hinc u).mpr (Or.inl rfl))
  rw [edgeShiftFamily_as_other_shift inc f e u v huv hinc hfirst hv hu]
  exact two_endpoint_W_le inc (edges.erase e) f x A R Δ hA hR
    (fun a ha => hx a (Finset.mem_of_mem_erase ha)) hratio
    (hpair.mono (Finset.erase_subset _ _))
    (fun w => (selectedDegree_mono inc (Finset.erase_subset _ _) w).trans (hdegree w)) u v hv hu

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingRecursion


/-! ===== transplanted module ZeroFreeness.Holant.CouplingTheorem ===== -/
section
set_option autoImplicit true


/-!
# Residual Holant coupling independence

This module supplies the actual normalized child Gibbs laws to the recursive
endpoint comparison.  Truncation outside the current degree is invisible to
the partition sum, and positive vertexwise normalization cancels from every
probability mass.  The final theorem has only the model hypotheses from the
residual-input lemma, with no assumed coupling bound.
-/

namespace ZeroFreeness.HolantCoupling

open scoped BigOperators
open PottsCI PottsCI.FinDist Holant

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Scaling signatures by positive vertex constants, with equality required
only at realizable degrees, leaves the normalized Gibbs law unchanged. -/
theorem signatureGibbs_eq_of_scaled_values (inc : E → V → Prop) (edges : Finset E)
    (f g : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (c : V → ℝ) (hc : ∀ v, 0 < c v)
    (hfg : ∀ v k, k ≤ selectedDegree inc edges v → (f v).value k = c v * (g v).value k) :
    signatureGibbs inc edges f x hx = signatureGibbs inc edges g x hx := by
  unfold signatureGibbs gibbs
  apply normalizeWeights_eq_of_scale _ _ _ _ _ _ (∏ v, c v)
    (Finset.prod_pos fun v _ => hc v)
  intro S
  unfold restrictedWeight
  split_ifs with hS
  · have hsig : signatureWeight inc (fun v => (f v).value) S =
        (∏ v, c v) * signatureWeight inc (fun v => (g v).value) S := by
      unfold signatureWeight
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ =>
        hfg v _ (selectedDegree_mono inc hS v)
    simp only [weight, hsig]
    ring
  · ring

theorem signatureGibbs_eq_of_values (inc : E → V → Prop) (edges : Finset E)
    (f g : V → Signature) (x : E → ℝ) (hx : ∀ e ∈ edges, 0 ≤ x e)
    (hfg : ∀ v k, k ≤ selectedDegree inc edges v → (f v).value k = (g v).value k) :
    signatureGibbs inc edges f x hx = signatureGibbs inc edges g x hx := by
  apply signatureGibbs_eq_of_scaled_values inc edges f g x hx (fun _ => 1)
    (fun _ => by norm_num)
  simpa only [one_mul] using hfg

/-- The zero-child signature truncation changes no probability mass. -/
theorem normalizedInstance_zero_child_law (H : NormalizedInstance V E) (e : E)
    (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    signatureGibbs H.incidence (H.edges.erase e) (H.zeroChild e).signature x hx =
      signatureGibbs H.incidence (H.edges.erase e) H.signature x hx := by
  apply signatureGibbs_eq_of_values
  intro v k hk
  simp [NormalizedInstance.zeroChild, Signature.normalizedResidual, hk, H.normalized]

/-- The positive scalar removed from the one-child cancels from the Gibbs
law even when the original conditioned edge has activity zero. -/
theorem normalizedInstance_one_child_law (H : NormalizedInstance V E) (e : E)
    (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    signatureGibbs H.incidence (H.edges.erase e)
        (edgeShiftFamily H.incidence H.signature e hs) x hx =
      signatureGibbs H.incidence (H.edges.erase e) (H.oneChild e he hs).signature x hx := by
  apply signatureGibbs_eq_of_scaled_values _ _ _ _ x hx
    (fun v => if H.incidence e v then (H.signature v).value 1 else 1)
  · intro v
    split_ifs with hv
    · exact hs v hv
    · norm_num
  · intro v k hk
    by_cases hv : H.incidence e v
    · simp only [edgeShiftFamily, hv, ↓reduceDIte, shifted_value, ↓reduceIte,
        NormalizedInstance.oneChild, Signature.normalizedResidual, hk]
      simp only [Nat.add_comm 1 k]
      exact (mul_div_cancel₀ ((H.signature v).value (k + 1)) (hs v hv).ne').symm
    · simp [edgeShiftFamily, NormalizedInstance.oneChild, Signature.normalizedResidual,
        hv, hk, H.normalized]

/-- Full residual-input coupling independence for the actual normalized
zero- and one-children, with the exact stated two-endpoint constant. -/
theorem normalizedInstance_child_W_le (H : NormalizedInstance V E)
    (x : E → ℝ) (A R : ℝ) (Δ : ℕ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hx : ∀ e ∈ H.edges, x e ∈ Set.Icc 0 R)
    (hratio : ∀ v k, (H.signature v).value (k + 1) ≤ A * (H.signature v).value k)
    (hpair : TwoEndpoints H.incidence H.edges)
    (hdegree : ∀ v, selectedDegree H.incidence H.edges v ≤ Δ)
    (e : E) (he : e ∈ H.edges) (hs : H.OneSurvives e) :
    W subsetHam
      (signatureGibbs H.incidence (H.edges.erase e) (H.zeroChild e).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1))
      (signatureGibbs H.incidence (H.edges.erase e) (H.oneChild e he hs).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1)) ≤
      2 * ((1 + A ^ 2 * R) ^ Δ - 1) := by
  rw [normalizedInstance_zero_child_law, ← normalizedInstance_one_child_law]
  exact edge_child_W_le H.incidence H.edges H.signature x A R Δ
    hA hR hx hratio hpair hdegree e he hs

/-- A finite residual signature family supplies one graph-size-independent
coupling constant.  All required growth inequalities are derived from its
finite maximum and log-concavity. -/
theorem residual_family_child_W_le (F : Finset Signature) (H : NormalizedInstance V E)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (x : E → ℝ) (R : ℝ) (Δ : ℕ)
    (hR : 0 ≤ R) (hx : ∀ e ∈ H.edges, x e ∈ Set.Icc 0 R)
    (hpair : TwoEndpoints H.incidence H.edges)
    (hdegree : ∀ v, selectedDegree H.incidence H.edges v ≤ Δ)
    (e : E) (he : e ∈ H.edges) (hs : H.OneSurvives e) :
    W subsetHam
      (signatureGibbs H.incidence (H.edges.erase e) (H.zeroChild e).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1))
      (signatureGibbs H.incidence (H.edges.erase e) (H.oneChild e he hs).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1)) ≤
      2 * ((1 + (residualGrowthBound F) ^ 2 * R) ^ Δ - 1) := by
  apply normalizedInstance_child_W_le H x (residualGrowthBound F) R Δ
    (residualGrowthBound_nonneg F) hR hx
  · intro v k
    apply all_ratios_le_of_first
    simpa only [H.normalized, mul_one] using residual_first_le_growthBound F (hF v)
  · exact hpair
  · exact hdegree

/-- Actual simple-graph edges satisfy the incidence hypothesis used above. -/
theorem graph_twoEndpoints (G : SimpleGraph V) :
    TwoEndpoints (graphIncidence : Sym2 V → V → Prop) G.edgeFinset := by
  intro e
  refine Sym2.inductionOn e fun u v => ?_
  intro he
  refine ⟨u, v, ?_, fun w => Sym2.mem_iff⟩
  have h := G.not_isDiag_of_mem_edgeFinset he
  simpa only [Sym2.mk_isDiag_iff] using h

/-- The cardinality formulation used by the bounded-instance geometry gives
exactly the pair-of-distinct-endpoints hypothesis of recursive coupling. -/
theorem twoEndpoints_of_card_two (inc : E → V → Prop) (edges : Finset E)
    (htwo : ∀ e ∈ edges, (Finset.univ.filter (inc e)).card = 2) : TwoEndpoints inc edges := by
  intro e he
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp (htwo e he)
  refine ⟨u, v, huv, fun w => ?_⟩
  have h : inc e w ↔ w ∈ Finset.univ.filter (inc e) := by simp
  rw [hset] at h
  simpa using h

/-- Encoding selected-edge subsets as Boolean configurations preserves the
transport bound with precisely the Hamming metric used in the manuscript. -/
theorem W_boolean_encoding_le (μ ν : FinDist (Finset E)) :
    W ham (mapLaw μ (fun S e => decide (e ∈ S)))
      (mapLaw ν (fun S e => decide (e ∈ S))) ≤ W subsetHam μ ν := by
  have h := W_mapLaw_le_add μ ν (fun S e => decide (e ∈ S))
    (fun S e => decide (e ∈ S)) subsetHam ham ham_nonneg 0
    (fun S T => by rw [← subsetHam_eq_ham]; simp)
  simpa using h

/-- The finite maximum used in the manuscript's explicit coupling constant.
Arity-zero signatures contribute zero because their value at one vanishes. -/
def residualCouplingA (F : Finset Signature) : ℝ :=
  (insert 0 ((residualFamily F).image fun g => g.value 1)).max'
    (Finset.insert_nonempty _ _)

theorem residualCouplingA_nonneg (F : Finset Signature) : 0 ≤ residualCouplingA F :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem residual_first_le_couplingA (F : Finset Signature) {g : Signature}
    (hg : g ∈ residualFamily F) : g.value 1 ≤ residualCouplingA F := by
  exact Finset.le_max' (insert 0 ((residualFamily F).image fun h => h.value 1))
    (g.value 1) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, hg, rfl⟩))

/-- Residual-family coupling independence with the exact finite maximum
`A = max ({0} ∪ {g(1) : g ∈ F_res})` from the body of the paper. -/
theorem residual_family_sharp_child_W_le (F : Finset Signature) (H : NormalizedInstance V E)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (x : E → ℝ) (R : ℝ) (Δ : ℕ)
    (hR : 0 ≤ R) (hx : ∀ e ∈ H.edges, x e ∈ Set.Icc 0 R)
    (hpair : TwoEndpoints H.incidence H.edges)
    (hdegree : ∀ v, selectedDegree H.incidence H.edges v ≤ Δ)
    (e : E) (he : e ∈ H.edges) (hs : H.OneSurvives e) :
    W subsetHam
      (signatureGibbs H.incidence (H.edges.erase e) (H.zeroChild e).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1))
      (signatureGibbs H.incidence (H.edges.erase e) (H.oneChild e he hs).signature x
        (fun a ha => (hx a (Finset.mem_of_mem_erase ha)).1)) ≤
      2 * ((1 + (residualCouplingA F) ^ 2 * R) ^ Δ - 1) := by
  apply normalizedInstance_child_W_le H x (residualCouplingA F) R Δ
    (residualCouplingA_nonneg F) hR hx
  · intro v k
    apply all_ratios_le_of_first
    simpa only [H.normalized, mul_one] using residual_first_le_couplingA F (hF v)
  · exact hpair
  · exact hdegree

end

end ZeroFreeness.HolantCoupling


end -- module ZeroFreeness.Holant.CouplingTheorem


/-! ===== transplanted module ZeroFreeness.Holant.ShellAdjacency ===== -/
section
set_option autoImplicit true


/-!
# Adjacent shell exteriors are children of an actual smaller instance

Fix all common selected shell edges and keep only one changed shell edge
and the exterior free.  The resulting residual instance has as its two
normalized children exactly the two exterior partition functions.  Every
normalization denominator is justified by structural feasibility, and no
activity is assumed positive.
-/
namespace ZeroFreeness.Holant
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- The actual edge sets for one feasible shell-coordinate change. -/
structure ShellBridgeData (H : NormalizedInstance V E) where
  exterior : Finset E
  selected : Finset E
  changed : E
  changed_not_exterior : changed ∉ exterior
  changed_not_selected : changed ∉ selected
  free_subset : insert changed exterior ⊆ H.edges
  selected_subset : selected ⊆ H.edges
  disjoint : Disjoint selected (insert changed exterior)
  feasible : Feasible H.incidence (realValues H.signature) (insert changed selected)

namespace ShellBridgeData
variable {H : NormalizedInstance V E} (D : ShellBridgeData H)

/-- Removing the changed selected bit leaves a structurally feasible shell. -/
theorem selected_feasible : Feasible H.incidence (realValues H.signature) D.selected :=
  feasible_downward H.incidence (realValues H.signature)
    (fun v _ _ hij hj => (H.signature v).initial_support hij hj)
    (Finset.subset_insert _ _) D.feasible

theorem exterior_subset : D.exterior ⊆ H.edges :=
  (Finset.subset_insert _ _).trans D.free_subset

theorem upper_selected_subset : insert D.changed D.selected ⊆ H.edges :=
  Finset.insert_subset (D.free_subset (Finset.mem_insert_self _ _)) D.selected_subset

theorem upper_disjoint : Disjoint (insert D.changed D.selected) D.exterior := by
  apply Finset.disjoint_left.mpr
  intro e he ho
  rcases Finset.mem_insert.mp he with rfl | he
  · exact D.changed_not_exterior ho
  · exact Finset.disjoint_left.mp D.disjoint he (Finset.mem_insert_of_mem ho)

/-- The bridge instance fixes common selected shell bits and leaves exactly
one shell edge and the exterior free. -/
def bridge : NormalizedInstance V E :=
  H.exteriorInstance (insert D.changed D.exterior) D.selected
    (H.exterior_bound _ _ D.free_subset D.selected_subset D.disjoint) D.selected_feasible

def lowerExterior : NormalizedInstance V E :=
  H.exteriorInstance D.exterior D.selected
    (H.exterior_bound _ _ D.exterior_subset D.selected_subset
      (D.disjoint.mono_right (Finset.subset_insert _ _))) D.selected_feasible

def upperExterior : NormalizedInstance V E :=
  H.exteriorInstance D.exterior (insert D.changed D.selected)
    (H.exterior_bound _ _ D.exterior_subset D.upper_selected_subset D.upper_disjoint) D.feasible

@[simp] theorem bridge_edges : D.bridge.edges = insert D.changed D.exterior := rfl
@[simp] theorem lowerExterior_edges : D.lowerExterior.edges = D.exterior := rfl
@[simp] theorem upperExterior_edges : D.upperExterior.edges = D.exterior := rfl

theorem changed_mem_bridge : D.changed ∈ D.bridge.edges := Finset.mem_insert_self _ _

/-- Every involved signature stays in the fixed residual family. -/
theorem bridge_family (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (v : V) : D.bridge.signature v ∈ residualFamily F :=
  H.exteriorInstance_family F hF _ _ _ _ v

theorem lowerExterior_family (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (v : V) : D.lowerExterior.signature v ∈ residualFamily F :=
  H.exteriorInstance_family F hF _ _ _ _ v

theorem upperExterior_family (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (v : V) : D.upperExterior.signature v ∈ residualFamily F :=
  H.exteriorInstance_family F hF _ _ _ _ v

/-- Structural feasibility of the upper shell makes the bridge's one-child
survive at both endpoints, even when the changed activity is zero. -/
theorem bridge_one_survives : D.bridge.OneSurvives D.changed := by
  intro v hv
  change H.incidence D.changed v at hv
  have hdeg : selectedDegree H.incidence (insert D.changed D.exterior) v =
      selectedDegree H.incidence D.exterior v + 1 := by
    simp [selectedDegree_insert H.incidence D.changed D.exterior D.changed_not_exterior, hv]
  have hn : 0 < (H.signature v).value (selectedDegree H.incidence D.selected v + 1) := by
    simpa [realValues, selectedDegree_insert H.incidence D.changed D.selected
      D.changed_not_selected, hv] using D.feasible v
  change 0 < (if 1 ≤ selectedDegree H.incidence (insert D.changed D.exterior) v then
    (H.signature v).value (selectedDegree H.incidence D.selected v + 1) /
      (H.signature v).value (selectedDegree H.incidence D.selected v) else 0)
  rw [if_pos (by omega)]
  exact div_pos hn (D.selected_feasible v)

/-- The bridge omits the original root edge, and hence is strictly smaller
than its parent. This is the required strict induction measure. -/
theorem bridge_card_lt {root : E} (hroot : root ∈ H.edges)
    (hrootfree : root ∉ insert D.changed D.exterior) : D.bridge.edges.card < H.edges.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨D.free_subset, ?_⟩
  intro heq
  exact hrootfree ((show insert D.changed D.exterior = H.edges from heq).symm ▸ hroot)

/-- The bridge's normalized zero-child is exactly the lower exterior
polynomial, as a function of all independent complex activities. -/
theorem zeroChild_complexPartition (z : E → ℂ) :
    (D.bridge.zeroChild D.changed).toInstance.complexPartition z =
      D.lowerExterior.toInstance.complexPartition z := by
  rw [NormalizedInstance.zeroChild_complexPartition]
  change partition H.incidence ((insert D.changed D.exterior).erase D.changed)
    (complexValues D.bridge.signature) z =
      partition H.incidence D.exterior (complexValues D.lowerExterior.signature) z
  rw [Finset.erase_insert D.changed_not_exterior]
  apply partition_congr_signatures
  intro v k hk
  have hk' : k ≤ selectedDegree H.incidence (insert D.changed D.exterior) v :=
    hk.trans (selectedDegree_mono H.incidence (Finset.subset_insert _ _) v)
  simp [complexValues, bridge, lowerExterior, NormalizedInstance.exteriorInstance,
    Signature.normalizedResidual, hk, hk']

/-- The bridge's normalized one-child is exactly the upper exterior;
normalizing twice cancels the common selected-shell scalar. -/
theorem oneChild_complexPartition (z : E → ℂ) :
    (D.bridge.oneChild D.changed D.changed_mem_bridge D.bridge_one_survives).toInstance.complexPartition z =
      D.upperExterior.toInstance.complexPartition z := by
  rw [NormalizedInstance.oneChild_complexPartition]
  change partition H.incidence ((insert D.changed D.exterior).erase D.changed)
    (normalizedChildSignature H.incidence (complexValues D.bridge.signature) D.changed) z =
      partition H.incidence D.exterior (complexValues D.upperExterior.signature) z
  rw [Finset.erase_insert D.changed_not_exterior]
  apply partition_congr_signatures
  intro v k hk
  have hbase : (H.signature v).value (selectedDegree H.incidence D.selected v) ≠ 0 :=
    (D.selected_feasible v).ne'
  by_cases hv : H.incidence D.changed v
  · have hdeg : selectedDegree H.incidence (insert D.changed D.exterior) v =
        selectedDegree H.incidence D.exterior v + 1 := by
      simp [selectedDegree_insert H.incidence D.changed D.exterior D.changed_not_exterior, hv]
    have hk1 : k + 1 ≤ selectedDegree H.incidence (insert D.changed D.exterior) v := by omega
    have h1 : 1 ≤ selectedDegree H.incidence (insert D.changed D.exterior) v := by omega
    simp only [normalizedChildSignature, complexValues, bridge, upperExterior,
      NormalizedInstance.exteriorInstance, Signature.normalizedResidual,
      if_pos hk1, if_pos h1, if_pos hk, Complex.ofReal_div,
      selectedDegree_insert H.incidence D.changed D.selected D.changed_not_selected,
      if_pos hv]
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hbase)]
    rw [Nat.add_assoc, Nat.add_comm k 1]
  · have hdeg : selectedDegree H.incidence (insert D.changed D.exterior) v =
        selectedDegree H.incidence D.exterior v := by
      simp [selectedDegree_insert H.incidence D.changed D.exterior D.changed_not_exterior, hv]
    simp [normalizedChildSignature, complexValues, bridge, upperExterior,
      NormalizedInstance.exteriorInstance, Signature.normalizedResidual,
      selectedDegree_insert H.incidence D.changed D.selected D.changed_not_selected,
      hv, hdeg, hk]

/-- Real normalizing denominators are identified by the same exact identities. -/
theorem zeroChild_realPartition (x : E → ℝ) :
    (D.bridge.zeroChild D.changed).toInstance.realPartition x =
      D.lowerExterior.toInstance.realPartition x := by
  apply Complex.ofReal_injective
  simpa only [← Instance.complexPartition_ofReal] using
    D.zeroChild_complexPartition (fun e => (x e : ℂ))

theorem oneChild_realPartition (x : E → ℝ) :
    (D.bridge.oneChild D.changed D.changed_mem_bridge D.bridge_one_survives).toInstance.realPartition x =
      D.upperExterior.toInstance.realPartition x := by
  apply Complex.ofReal_injective
  simpa only [← Instance.complexPartition_ofReal] using
    D.oneChild_complexPartition (fun e => (x e : ℂ))

/-- Therefore the exact normalized exterior quotient is an inductive child
quotient on a strictly smaller actual residual instance. -/
theorem exterior_quotient_eq_child_quotient (z : E → ℂ) (x : E → ℝ) :
    (D.upperExterior.toInstance.complexPartition z /
        (D.upperExterior.toInstance.realPartition x : ℂ)) /
      (D.lowerExterior.toInstance.complexPartition z /
        (D.lowerExterior.toInstance.realPartition x : ℂ)) =
    ((D.bridge.oneChild D.changed D.changed_mem_bridge D.bridge_one_survives).toInstance.complexPartition z /
        ((D.bridge.oneChild D.changed D.changed_mem_bridge D.bridge_one_survives).toInstance.realPartition x : ℂ)) /
      ((D.bridge.zeroChild D.changed).toInstance.complexPartition z /
        ((D.bridge.zeroChild D.changed).toInstance.realPartition x : ℂ)) := by
  rw [D.oneChild_complexPartition, D.zeroChild_complexPartition,
    D.oneChild_realPartition, D.zeroChild_realPartition]

end ShellBridgeData
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ShellAdjacency


/-! ===== transplanted module ZeroFreeness.Coupling.Foundations.HammingResponses ===== -/
section
set_option autoImplicit true


/-! Single-coordinate response bounds accumulate along actual Hamming
geodesics. These results include the empty vertex set and require neither
a supplied global Lipschitz bound nor a supplied multi-coordinate ratio. -/
namespace ZeroFreeness
open PottsCI
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

theorem exists_update_of_hamCard_eq_one {sigma eta : V → C}
    (h : hamCard sigma eta = 1) :
    ∃ u, eta = Function.update sigma u (eta u) := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  refine ⟨u, ?_⟩
  funext w
  by_cases hw : w = u
  · subst w
    simp
  · have he : sigma w = eta w := by
      by_contra hn
      have hm : w ∈ Finset.univ.filter (fun t => sigma t ≠ eta t) := by simp [hn]
      rw [hu] at hm
      exact hw (Finset.mem_singleton.mp hm)
    simp [hw, he]

section Additive
variable {E : Type*} [SeminormedAddCommGroup E]

theorem norm_sub_le_ham_of_adjacent (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma eta, hamCard sigma eta = 1 → ‖f sigma - f eta‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  have main : ∀ k : ℕ, ∀ sigma eta, hamCard sigma eta = k →
      ‖f sigma - f eta‖ ≤ alpha * k := by
    intro k
    induction k with
    | zero =>
      intro sigma eta he
      have heq := hamCard_eq_zero he
      simp [heq]
    | succ k ih =>
      intro sigma eta he
      obtain ⟨mid, hfirst, hrest⟩ := exists_intermediate he
      calc
        ‖f sigma - f eta‖ = ‖(f sigma - f mid) + (f mid - f eta)‖ := by
          congr 1
          abel
        _ ≤ ‖f sigma - f mid‖ + ‖f mid - f eta‖ := norm_add_le _ _
        _ ≤ alpha + alpha * k := add_le_add (hstep sigma mid hfirst) (ih mid eta hrest)
        _ = alpha * (k + 1 : ℕ) := by push_cast; ring
  exact main (hamCard sigma eta) sigma eta rfl

theorem norm_sub_le_ham_of_coordinates (f : (V → C) → E) {alpha : ℝ}
    (hstep : ∀ sigma u c, ‖f (Function.update sigma u c) - f sigma‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * ham sigma eta := by
  apply norm_sub_le_ham_of_adjacent f _ sigma eta
  intro x y hxy
  obtain ⟨u, he⟩ := exists_update_of_hamCard_eq_one hxy
  rw [he, norm_sub_rev]
  exact hstep x u _

theorem norm_sub_le_card_of_coordinates (f : (V → C) → E) {alpha : ℝ}
    (ha : 0 ≤ alpha)
    (hstep : ∀ sigma u c, ‖f (Function.update sigma u c) - f sigma‖ ≤ alpha)
    (sigma eta : V → C) : ‖f sigma - f eta‖ ≤ alpha * Fintype.card V :=
  (norm_sub_le_ham_of_coordinates f hstep sigma eta).trans
    (mul_le_mul_of_nonneg_left (ham_le_card sigma eta) ha)

end Additive

theorem le_pow_hamCard_mul_of_adjacent (f : (V → C) → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hstep : ∀ sigma eta, hamCard sigma eta = 1 → f sigma ≤ H * f eta)
    (sigma eta : V → C) : f sigma ≤ H ^ hamCard sigma eta * f eta := by
  have main : ∀ k : ℕ, ∀ sigma eta, hamCard sigma eta = k → f sigma ≤ H ^ k * f eta := by
    intro k
    induction k with
    | zero =>
      intro sigma eta he
      have heq := hamCard_eq_zero he
      simp [heq]
    | succ k ih =>
      intro sigma eta he
      obtain ⟨mid, hfirst, hrest⟩ := exists_intermediate he
      calc
        f sigma ≤ H * f mid := hstep sigma mid hfirst
        _ ≤ H * (H ^ k * f eta) := mul_le_mul_of_nonneg_left (ih mid eta hrest) hH
        _ = H ^ (k + 1) * f eta := by rw [pow_succ]; ring
  exact main (hamCard sigma eta) sigma eta rfl

theorem le_pow_hamCard_mul_of_coordinates (f : (V → C) → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hstep : ∀ sigma u c, f (Function.update sigma u c) ≤ H * f sigma)
    (sigma eta : V → C) : f sigma ≤ H ^ hamCard sigma eta * f eta := by
  apply le_pow_hamCard_mul_of_adjacent f hH _ sigma eta
  intro x y hxy
  have hyx : hamCard y x = 1 := by rw [hamCard_comm, hxy]
  obtain ⟨u, he⟩ := exists_update_of_hamCard_eq_one hyx
  rw [he]
  exact hstep y u _

theorem le_pow_card_mul_of_coordinates (f : (V → C) → ℝ) {H : ℝ} (hH : 1 ≤ H)
    (hf : ∀ sigma, 0 ≤ f sigma)
    (hstep : ∀ sigma u c, f (Function.update sigma u c) ≤ H * f sigma)
    (sigma eta : V → C) : f sigma ≤ H ^ Fintype.card V * f eta := by
  apply (le_pow_hamCard_mul_of_coordinates f (le_trans zero_le_one hH) hstep sigma eta).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH (hamCard_le_card sigma eta)) (hf eta)

theorem ratio_le_pow_card_of_coordinates (f : (V → C) → ℝ) {H : ℝ} (hH : 1 ≤ H)
    (hf : ∀ sigma, 0 < f sigma)
    (hstep : ∀ sigma u c, f (Function.update sigma u c) ≤ H * f sigma)
    (sigma eta : V → C) : f sigma / f eta ≤ H ^ Fintype.card V :=
  (div_le_iff₀ (hf eta)).mpr
    (le_pow_card_mul_of_coordinates f hH (fun x => (hf x).le) hstep sigma eta)

omit [DecidableEq C] in
theorem shell_configuration_count [Fintype C] :
    Fintype.card (V → C) = (Fintype.card C) ^ Fintype.card V := Fintype.card_fun

end
end ZeroFreeness


end -- module ZeroFreeness.Coupling.Foundations.HammingResponses


/-! ===== transplanted module ZeroFreeness.Holant.SupportGeometry ===== -/
section
set_option autoImplicit true


/-!
# Geodesics in downward-closed Boolean supports

Removing selected coordinates preserves feasibility. To move between two
feasible assignments, remove differing selected coordinates first, and only
then add coordinates belonging to the target. This gives a Hamming geodesic
entirely inside the feasible support, so one-coordinate response estimates
imply the full Lipschitz estimate on that support.
-/

namespace ZeroFreeness.Holant
open Finset PottsCI
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A Boolean support is closed under deleting selected coordinates. -/
def BooleanDownwardClosed (S : Set (E → Bool)) : Prop :=
  ∀ ⦃σ τ⦄, σ ∈ S → (∀ e, τ e = true → σ e = true) → τ ∈ S

/-- Updating a differing coordinate to its target value is one exact step
of a Hamming geodesic. -/
theorem hamCard_update_toward {σ τ : E → Bool} {e : E} (he : σ e ≠ τ e) :
    hamCard σ (Function.update σ e (τ e)) = 1 ∧
      hamCard (Function.update σ e (τ e)) τ + 1 = hamCard σ τ := by
  constructor
  · have hs : (univ.filter fun v => σ v ≠ Function.update σ e (τ e) v) = {e} := by
      ext v
      by_cases hv : v = e
      · subst v
        simp [he]
      · simp [hv]
    simp only [hamCard, hs, card_singleton]
  · have hs : (univ.filter fun v => Function.update σ e (τ e) v ≠ τ v) =
        (univ.filter fun v => σ v ≠ τ v).erase e := by
      ext v
      by_cases hv : v = e
      · subst v
        simp
      · simp [hv]
    have hm : e ∈ univ.filter fun v => σ v ≠ τ v := by simp [he]
    simp only [hamCard, hs, card_erase_of_mem hm]
    have := card_pos.mpr ⟨e, hm⟩
    omega

/-- Every nontrivial pair has a feasible neighbor one unit closer to the
target. The argument chooses a deletion whenever a deletion is available. -/
theorem exists_feasible_intermediate {S : Set (E → Bool)} (hS : BooleanDownwardClosed S)
    {σ τ : E → Bool} (hσ : σ ∈ S) (hτ : τ ∈ S) {k : ℕ}
    (hd : hamCard σ τ = k + 1) :
    ∃ ζ ∈ S, hamCard σ ζ = 1 ∧ hamCard ζ τ = k := by
  have hchoice : ∃ e, σ e ≠ τ e ∧ Function.update σ e (τ e) ∈ S := by
    by_cases hremove : ∃ e, σ e = true ∧ τ e = false
    · obtain ⟨e, heσ, heτ⟩ := hremove
      refine ⟨e, by simp [heσ, heτ], hS hσ ?_⟩
      intro v hv
      by_cases hve : v = e
      · subst v
        simp [heτ] at hv
      · simpa [hve] using hv
    · have hne : (univ.filter fun e => σ e ≠ τ e).Nonempty := by
        rw [← card_pos, ← hamCard, hd]
        omega
      obtain ⟨e, he⟩ := hne
      have he' : σ e ≠ τ e := (mem_filter.mp he).2
      refine ⟨e, he', hS hτ ?_⟩
      intro v hv
      by_cases hve : v = e
      · subst v
        simpa using hv
      · have hvσ : σ v = true := by simpa [hve] using hv
        cases hvτ : τ v with
        | false => exact (hremove ⟨v, hvσ, hvτ⟩).elim
        | true => rfl
  obtain ⟨e, he, hf⟩ := hchoice
  obtain ⟨hfirst, hrest⟩ := hamCard_update_toward he
  exact ⟨Function.update σ e (τ e), hf, hfirst, by omega⟩

/-- An explicit feasible path uses exactly the Hamming number of edges.
The list following `σ` has one entry for each single-coordinate change. -/
theorem exists_feasible_hamming_path {S : Set (E → Bool)} (hS : BooleanDownwardClosed S)
    {σ τ : E → Bool} (hσ : σ ∈ S) (hτ : τ ∈ S) :
    ∃ path : List (E → Bool),
      (σ :: path).IsChain (fun x y => hamCard x y = 1) ∧
      (σ :: path).getLast? = some τ ∧ path.length = hamCard σ τ ∧
      ∀ ζ ∈ σ :: path, ζ ∈ S := by
  have main : ∀ k : ℕ, ∀ σ τ : E → Bool, σ ∈ S → τ ∈ S → hamCard σ τ = k →
      ∃ path : List (E → Bool),
        (σ :: path).IsChain (fun x y => hamCard x y = 1) ∧
        (σ :: path).getLast? = some τ ∧ path.length = k ∧
        ∀ ζ ∈ σ :: path, ζ ∈ S := by
    intro k
    induction k with
    | zero =>
      intro σ τ hσ _ hd
      have heq := hamCard_eq_zero hd
      subst τ
      exact ⟨[], List.isChain_singleton _, by simp, rfl, by simpa using hσ⟩
    | succ k ih =>
      intro σ τ hσ hτ hd
      obtain ⟨ζ, hζ, hfirst, hrest⟩ := exists_feasible_intermediate hS hσ hτ hd
      obtain ⟨path, hchain, hlast, hlength, hfeas⟩ := ih ζ τ hζ hτ hrest
      refine ⟨ζ :: path, ?_, ?_, by simp [hlength], ?_⟩
      · exact hchain.cons (by simpa using hfirst)
      · simpa using hlast
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hσ
        · exact hfeas w hw
  exact main (hamCard σ τ) σ τ hσ hτ rfl

/-- Single-coordinate bounds extend to the full feasible domain, without
assuming that an arbitrary update preserves feasibility. -/
theorem norm_sub_le_ham_on_downward_support {S : Set (E → Bool)}
    (hS : BooleanDownwardClosed S) {X : Type*} [SeminormedAddCommGroup X]
    (f : S → X) {α : ℝ}
    (hstep : ∀ σ τ : S, hamCard σ.val τ.val = 1 → ‖f σ - f τ‖ ≤ α)
    (σ τ : S) : ‖f σ - f τ‖ ≤ α * ham σ.val τ.val := by
  have main : ∀ k : ℕ, ∀ σ τ : S, hamCard σ.val τ.val = k →
      ‖f σ - f τ‖ ≤ α * k := by
    intro k
    induction k with
    | zero =>
      intro σ τ hd
      have heq : σ = τ := Subtype.ext (hamCard_eq_zero hd)
      simp [heq]
    | succ k ih =>
      intro σ τ hd
      obtain ⟨ζ, hζ, hfirst, hrest⟩ := exists_feasible_intermediate hS σ.property τ.property hd
      let ζ' : S := ⟨ζ, hζ⟩
      calc
        ‖f σ - f τ‖ = ‖(f σ - f ζ') + (f ζ' - f τ)‖ := by
          congr 1
          abel
        _ ≤ ‖f σ - f ζ'‖ + ‖f ζ' - f τ‖ := norm_add_le _ _
        _ ≤ α + α * k := add_le_add (hstep σ ζ' hfirst) (ih ζ' τ hrest)
        _ = α * (k + 1 : ℕ) := by push_cast; ring
  exact main (hamCard σ.val τ.val) σ τ rfl

/-- The same local response estimate also bounds the oscillation by the
number of shell coordinates, as required for the complex-average lemma. -/
theorem norm_sub_le_card_on_downward_support {S : Set (E → Bool)}
    (hS : BooleanDownwardClosed S) {X : Type*} [SeminormedAddCommGroup X]
    (f : S → X) {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ σ τ : S, hamCard σ.val τ.val = 1 → ‖f σ - f τ‖ ≤ α)
    (σ τ : S) : ‖f σ - f τ‖ ≤ α * Fintype.card E :=
  (norm_sub_le_ham_on_downward_support hS f hstep σ τ).trans
    (mul_le_mul_of_nonneg_left (ham_le_card σ.val τ.val) hα)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.SupportGeometry


/-! ===== transplanted module ZeroFreeness.Holant.ShellLipschitz ===== -/
section
set_option autoImplicit true


/-! Single-coordinate exterior estimates imply the exact Lipschitz and
oscillation bounds on the structurally feasible common shell domain. -/
namespace ZeroFreeness.Holant
open Finset PottsCI HolantCoupling
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Convert a Boolean assignment to its selected finite subset. -/
def selectedSubset (σ : E → Bool) : Finset E := univ.filter fun e => σ e = true

@[simp] theorem mem_selectedSubset (σ : E → Bool) (e : E) :
    e ∈ selectedSubset σ ↔ σ e = true := by simp [selectedSubset]

@[simp] theorem selectedSubset_decide (S : Finset E) :
    selectedSubset (fun e => decide (e ∈ S)) = S := by
  ext e
  simp

theorem decide_selectedSubset (σ : E → Bool) :
    (fun e => decide (e ∈ selectedSubset σ)) = σ := by
  funext e
  cases he : σ e <;> simp [he]

@[simp] theorem selectedSubset_update_true (σ : E → Bool) (e : E) :
    selectedSubset (Function.update σ e true) = insert e (selectedSubset σ) := by
  ext a
  by_cases h : a = e
  · subst a
    simp
  · simp [h]

@[simp] theorem selectedSubset_update_false (σ : E → Bool) (e : E) :
    selectedSubset (Function.update σ e false) = (selectedSubset σ).erase e := by
  ext a
  by_cases h : a = e
  · subst a
    simp
  · simp [h]

/-- Exactly one of two neighboring finite subsets is obtained by adding one
edge to the other. -/
theorem selectedSubset_adjacent_insert {σ τ : E → Bool} (hd : hamCard σ τ = 1) :
    (∃ a, a ∉ selectedSubset σ ∧ selectedSubset τ = insert a (selectedSubset σ)) ∨
    (∃ a, a ∉ selectedSubset τ ∧ selectedSubset σ = insert a (selectedSubset τ)) := by
  obtain ⟨a, ht⟩ := ZeroFreeness.exists_update_of_hamCard_eq_one hd
  have hne : σ a ≠ τ a := by
    intro h
    have hfun : σ = τ := by
      rw [ht, ← h, Function.update_eq_self]
    simp [hfun, hamCard_self] at hd
  cases hσ : σ a <;> cases hτ : τ a
  · exact (hne (by simp [hσ, hτ])).elim
  · left
    refine ⟨a, by simp [hσ], ?_⟩
    rw [ht, hτ, selectedSubset_update_true]
  · right
    refine ⟨a, by simp [hτ], ?_⟩
    rw [ht, hτ, selectedSubset_update_false,
      insert_erase (by simp [hσ])]
  · exact (hne (by simp [hσ, hτ])).elim

/-- Downward closure of actual structural shell states. -/
theorem shellStates_downward (H : NormalizedInstance V E) (S : Finset E)
    {ξ η : Finset E} (hξ : ξ ∈ H.shellStates S) (hηξ : η ⊆ ξ) :
    η ∈ H.shellStates S := by
  obtain ⟨hξS, hf⟩ := (H.mem_shellStates S ξ).1 hξ
  apply (H.mem_shellStates S η).2
  refine ⟨hηξ.trans hξS, ?_⟩
  exact feasible_downward H.incidence (realValues H.signature)
    (fun v _ _ hij hj => (H.signature v).initial_support hij hj) hηξ hf

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E} (P : RootSeparator H e)

theorem states_downward {ξ η : Finset E} (hξ : ξ ∈ P.states) (hηξ : η ⊆ ξ) :
    η ∈ P.states := shellStates_downward (H.zeroChild e) P.shell hξ hηξ

/-- The concrete common shell support expressed in Boolean coordinates. -/
def booleanStates : Set (E → Bool) := {σ | selectedSubset σ ∈ P.states}

theorem booleanStates_downward : BooleanDownwardClosed P.booleanStates := by
  intro σ τ hσ hτσ
  apply P.states_downward hσ
  intro a ha
  exact (mem_selectedSubset σ a).2 (hτσ a ((mem_selectedSubset τ a).1 ha))

/-- The insertion response estimate extends to Hamming distance on the
actual common support `P.State`, using only genuine feasible states. -/
theorem response_lipschitz (h : P.State → ℂ) {α : ℝ}
    (hstep : ∀ ξ η : P.State, ∀ a, a ∉ ξ.val → η.val = insert a ξ.val →
      ‖h η - h ξ‖ ≤ α) (ξ η : P.State) :
    ‖h ξ - h η‖ ≤ α * subsetHam ξ.val η.val := by
  let f : P.booleanStates → ℂ := fun σ => h ⟨selectedSubset σ.val, σ.property⟩
  have hf : ∀ σ τ : P.booleanStates, hamCard σ.val τ.val = 1 → ‖f σ - f τ‖ ≤ α := by
    intro σ τ hd
    rcases selectedSubset_adjacent_insert hd with ⟨a, ha, heq⟩ | ⟨a, ha, heq⟩
    · simpa only [f, norm_sub_rev] using
        hstep ⟨selectedSubset σ.val, σ.property⟩ ⟨selectedSubset τ.val, τ.property⟩ a ha heq
    · exact hstep ⟨selectedSubset τ.val, τ.property⟩ ⟨selectedSubset σ.val, σ.property⟩ a ha heq
  let ξ' : P.booleanStates := ⟨fun a => decide (a ∈ ξ.val), by
    change selectedSubset (fun a => decide (a ∈ ξ.val)) ∈ P.states
    simpa only [selectedSubset_decide] using ξ.property⟩
  let η' : P.booleanStates := ⟨fun a => decide (a ∈ η.val), by
    change selectedSubset (fun a => decide (a ∈ η.val)) ∈ P.states
    simpa only [selectedSubset_decide] using η.property⟩
  have hbound := norm_sub_le_ham_on_downward_support P.booleanStates_downward f hf ξ' η'
  simpa only [f, ξ', η', selectedSubset_decide, ← subsetHam_eq_ham] using hbound

/-- Because both states select only shell edges, their ambient subset-Hamming
distance is bounded by the number of actual shell variables. -/
theorem state_subsetHam_le_card (ξ η : P.State) : subsetHam ξ.val η.val ≤ P.shell.card := by
  unfold subsetHam
  have hpoint : ∀ a, (if a ∈ ξ.val ↔ a ∈ η.val then (0 : ℝ) else 1) ≤
      if a ∈ P.shell then 1 else 0 := by
    intro a
    by_cases ha : a ∈ P.shell
    · split_ifs <;> norm_num
    · have hξ : a ∉ ξ.val := fun hx => ha (P.state_subset ξ hx)
      have hη : a ∉ η.val := fun hx => ha (P.state_subset η hx)
      simp [ha, hξ, hη]
  calc
    _ ≤ ∑ a, if a ∈ P.shell then (1 : ℝ) else 0 := sum_le_sum fun a _ => hpoint a
    _ = P.shell.card := by simp

/-- The actual shell cardinality, rather than ambient edge count, controls
the oscillation used in the complex-average estimate. -/
theorem response_oscillation (h : P.State → ℂ) {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ ξ η : P.State, ∀ a, a ∉ ξ.val → η.val = insert a ξ.val →
      ‖h η - h ξ‖ ≤ α) (ξ η : P.State) :
    ‖h ξ - h η‖ ≤ P.shell.card * α := by
  exact (P.response_lipschitz h hstep ξ η).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (P.state_subsetHam_le_card ξ η) hα)

end RootSeparator
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ShellLipschitz


/-! ===== transplanted module ZeroFreeness.Analysis.AnalyticLog ===== -/
section
set_option autoImplicit true


/-!
# Normalized analytic logarithms on disks

These are logarithms of functions, rather than pointwise principal
logarithms. Their derivative and base value make the branch explicit.
This is the branch infrastructure required by the Potts shell induction.
-/

namespace ZeroFreeness

open Set Metric Complex

noncomputable section

/-- A holomorphic nonzero function on a disk has a logarithm of its response
relative to the center. This construction does not require its image to
avoid the principal-logarithm branch cut. -/
theorem exists_normalized_log_on_ball (f : ℂ → ℂ) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hnz : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧
      (∀ z ∈ ball c r, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ ball c r, exp (L z) = f z / f c := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hquot : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨L, hLc, hL⟩ := hquot.isExactOn_ball.with_val_at c 0
  refine ⟨L, hLc, hL, ?_⟩
  have hprod : ∀ z ∈ ball c r,
      HasDerivAt (fun w => f w * exp (-L w)) 0 z := by
    intro z hz
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      ((hL z hz).neg.cexp)
    convert hd using 1 <;> first | rfl | (field_simp [hnz z hz]; ring)
  intro z hz
  have heq : f z * exp (-L z) = f c * exp (-L c) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (hprod w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hprod w hw).deriv) hz hc
  rw [hLc, neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv] at heq
  apply (eq_div_iff (hnz c hc)).mpr
  have hmul := (div_eq_iff (exp_ne_zero (L z))).mp heq
  simpa only [mul_comm] using hmul.symm

/-- Equal derivatives and an equal center value fix a branch uniquely. -/
theorem normalized_log_unique_on_ball {c : ℂ} {r : ℝ} (hr : 0 < r)
    (L M g : ℂ → ℂ)
    (hL : ∀ z ∈ ball c r, HasDerivAt L (g z) z)
    (hM : ∀ z ∈ ball c r, HasDerivAt M (g z) z)
    (hc : L c = M c) : EqOn L M (ball c r) := by
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (fun z hz => (hL z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hM z hz).differentiableAt.differentiableWithinAt)
  · intro z hz
    rw [(hL z hz).deriv, (hM z hz).deriv]
  · exact mem_ball_self hr
  · exact hc

/-- Two holomorphic logarithm branches of the same nonzero function agree
on the disk once their center values agree. This discharges the branch
identifications used when changing a shell color. -/
theorem logs_eq_on_ball_of_exp_eq {c : ℂ} {r : ℝ} (hr : 0 < r)
    (L M : ℂ → ℂ)
    (hL : DifferentiableOn ℂ L (ball c r))
    (hM : DifferentiableOn ℂ M (ball c r))
    (hexp : EqOn (fun z => exp (L z)) (fun z => exp (M z)) (ball c r))
    (hc : L c = M c) : EqOn L M (ball c r) := by
  apply isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected hL hM
  · intro z hz
    have hDL := (hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have hDM := (hM.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
    have heq := hexp.deriv isOpen_ball hz
    rw [hDL.deriv, hDM.deriv] at heq
    have hexpz : exp (L z) = exp (M z) := hexp hz
    rw [hexpz] at heq
    exact mul_left_cancel₀ (exp_ne_zero (M z)) heq
  · exact mem_ball_self hr
  · exact hc

end
end ZeroFreeness


end -- module ZeroFreeness.Analysis.AnalyticLog


/-! ===== transplanted module ZeroFreeness.Holant.Paths ===== -/
section
set_option autoImplicit true


/-! Activity paths used to state the simultaneous Holant induction.
The complex parameter varies on a disk, while each edge activity can move
independently. A finite-dimensional ray lemma recovers arbitrary points of
the product neighborhood at the end. -/
namespace ZeroFreeness.Holant
open Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq E]
set_option linter.unusedSectionVars false

structure ActivityPath (edges : Finset E) (R ε : ℝ) where
  base : E → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  activity : ℂ → E → ℂ
  realBox : ∀ e ∈ edges, base e ∈ Icc 0 R
  at_zero : ∀ e ∈ edges, activity 0 e = (base e : ℂ)
  differentiable : ∀ e ∈ edges, DifferentiableOn ℂ (fun t => activity t e) (ball 0 radius)
  near : ∀ t ∈ ball 0 radius, ∀ e ∈ edges, ‖activity t e - (base e : ℂ)‖ < ε

namespace ActivityPath

def restrict {edges A : Finset E} {R ε : ℝ} (p : ActivityPath edges R ε) (hA : A ⊆ edges) :
    ActivityPath A R ε where
  base := p.base
  radius := p.radius
  radius_pos := p.radius_pos
  activity := p.activity
  realBox e he := p.realBox e (hA he)
  at_zero e he := p.at_zero e (hA he)
  differentiable e he := p.differentiable e (hA he)
  near t ht e he := p.near t ht e (hA he)

theorem partition_differentiable {edges : Finset E} {R ε : ℝ}
    (p : ActivityPath edges R ε) (inc : E → V → Prop) (f : V → ℕ → ℂ) :
    DifferentiableOn ℂ (fun t => partition inc edges f (p.activity t)) (ball 0 p.radius) := by
  unfold partition weight
  apply DifferentiableOn.fun_sum
  intro S hS
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.fun_finsetProd
  intro e he
  exact p.differentiable e ((Finset.mem_powerset.mp hS) he)

theorem partition_at_zero {edges : Finset E} {R ε : ℝ}
    (p : ActivityPath edges R ε) (inc : E → V → Prop) (f : V → ℕ → ℂ) :
    partition inc edges f (p.activity 0) = partition inc edges f (fun e => (p.base e : ℂ)) := by
  apply Finset.sum_congr rfl
  intro S hS
  unfold weight
  congr 1
  exact Finset.prod_congr rfl (fun e he => p.at_zero e ((Finset.mem_powerset.mp hS) he))

theorem instance_differentiable (H : Instance V E) {R ε : ℝ}
    (p : ActivityPath H.edges R ε) :
    DifferentiableOn ℂ (fun t => H.complexPartition (p.activity t)) (ball 0 p.radius) :=
  p.partition_differentiable H.incidence (complexValues H.signature)

theorem instance_at_zero (H : Instance V E) {R ε : ℝ}
    (p : ActivityPath H.edges R ε) :
    H.complexPartition (p.activity 0) = (H.realPartition p.base : ℂ) := by
  rw [Instance.complexPartition, p.partition_at_zero]
  exact H.complexPartition_ofReal p.base

end ActivityPath

/-- Every point of a coordinatewise tube lies on an admissible analytic
path at parameter one, strictly inside its parameter disk. -/
theorem exists_activity_path_to (edges : Finset E) {R ε : ℝ} (hε : 0 < ε)
    (x : E → ℝ) (z : E → ℂ) (hx : ∀ e ∈ edges, x e ∈ Icc 0 R)
    (hz : ∀ e ∈ edges, ‖z e - (x e : ℂ)‖ < ε) :
    ∃ p : ActivityPath edges R ε, 1 < p.radius ∧ ∀ e ∈ edges, p.activity 1 e = z e := by
  let d : edges → ℂ := fun e => z e - (x e : ℂ)
  let m : ℝ := ‖d‖
  have hm0 : 0 ≤ m := norm_nonneg _
  have hmε : m < ε := (pi_norm_lt_iff hε).mpr (fun e => hz e e.property)
  have hmp : 0 < m + 1 := by linarith
  let r := (ε + 1) / (m + 1)
  have hr1 : 1 < r := by
    apply (lt_div_iff₀ hmp).mpr
    linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hrm : r * m < ε := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hmp).mpr
    nlinarith
  let p : ActivityPath edges R ε := {
    base := x
    radius := r
    radius_pos := hr0
    activity := fun t e => (x e : ℂ) + t * (z e - (x e : ℂ))
    realBox := hx
    at_zero := by intros; simp
    differentiable := by intros; fun_prop
    near := by
      intro t ht e he
      simp only [add_sub_cancel_left, norm_mul]
      have ht' : ‖t‖ ≤ r :=
        (show ‖t‖ < r by simpa [mem_ball, dist_eq_norm] using ht).le
      have hd : ‖z e - (x e : ℂ)‖ ≤ m := norm_le_pi_norm d ⟨e, he⟩
      exact (mul_le_mul ht' hd (norm_nonneg _) hr0.le).trans_lt hrm }
  exact ⟨p, hr1, by intros; simp [p]⟩

/-- Two already nonzero analytic child partitions have an actual normalized
response logarithm, without requiring their images to avoid a branch cut. -/
theorem exists_child_response_log (P Q : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hP : DifferentiableOn ℂ P (ball 0 r)) (hQ : DifferentiableOn ℂ Q (ball 0 r))
    (hnP : ∀ t ∈ ball 0 r, P t ≠ 0) (hnQ : ∀ t ∈ ball 0 r, Q t ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 r) ∧ L 0 = 0 ∧
      ∀ t ∈ ball 0 r, Complex.exp (L t) = (P t / P 0) / (Q t / Q 0) := by
  obtain ⟨LP, hLP0, hLP, heP⟩ := exists_normalized_log_on_ball P hr hP hnP
  obtain ⟨LQ, hLQ0, hLQ, heQ⟩ := exists_normalized_log_on_ball Q hr hQ hnQ
  refine ⟨fun t => LP t - LQ t, ?_, by simp [hLP0, hLQ0], ?_⟩
  · apply DifferentiableOn.sub
    · exact fun t ht => (hLP t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hLQ t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [Complex.exp_sub, heP t ht, heQ t ht]

/-- The response property used in strong induction quantifies actual
analytic branches. The accompanying nonvanishing induction guarantees
their existence; this definition cannot replace that obligation. -/
def ResponseBound (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) {R ε : ℝ} (p : ActivityPath H.edges R ε) (α : ℝ) : Prop :=
  ∀ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 p.radius) → L 0 = 0 →
    (∀ t ∈ ball 0 p.radius, Complex.exp (L t) =
      ((H.oneChild e he hs).toInstance.complexPartition (p.activity t) /
        ((H.oneChild e he hs).toInstance.realPartition p.base : ℂ)) /
      ((H.zeroChild e).toInstance.complexPartition (p.activity t) /
        ((H.zeroChild e).toInstance.realPartition p.base : ℂ))) →
    ∀ t ∈ ball 0 p.radius, ‖L t‖ ≤ α

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Paths


/-! ===== transplanted module ZeroFreeness.Holant.InductiveExterior ===== -/
section
set_option autoImplicit true


/-!
# The genuine inductive exterior response

Construct analytic normalized logarithms of the actual exterior partitions.
For two feasible shell assignments differing by one edge, their logarithm
difference is a response of an actual smaller residual instance.  Applying
the smaller-instance induction hypothesis yields the shell Lipschitz and
oscillation estimates rather than assuming those estimates.
-/
namespace ZeroFreeness.Holant
open Finset PottsCI HolantCoupling Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E} (P : RootSeparator H e)

theorem exterior_parent_subset : P.exterior ⊆ H.edges :=
  P.exterior_subset.trans (Finset.erase_subset e H.edges)

theorem exterior_card_lt (he : e ∈ H.edges) : P.exterior.card < H.edges.card :=
  (Finset.card_le_card P.exterior_subset).trans_lt (H.zeroChild_card_lt e he)

/-- Turn a concrete feasible single-shell-edge insertion into bridge data. -/
def adjacentBridgeData (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) : ShellBridgeData (H.zeroChild e) where
  exterior := P.exterior
  selected := ξ.val
  changed := a
  changed_not_exterior := by
    have haS : a ∈ P.shell := P.state_subset η (by rw [hη]; simp)
    exact fun haO => Finset.disjoint_left.mp P.shell_exterior haS haO
  changed_not_selected := ha
  free_subset := by
    apply Finset.insert_subset
    · apply P.shell_subset
      exact P.state_subset η (by rw [hη]; simp)
    · exact P.exterior_subset
  selected_subset := (P.state_subset ξ).trans P.shell_subset
  disjoint := by
    apply Finset.disjoint_insert_right.mpr
    exact ⟨ha, P.shell_exterior.mono_left (P.state_subset ξ)⟩
  feasible := by
    rw [← hη]
    exact P.state_feasible η

def adjacentBridge (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) : NormalizedInstance V E :=
  (P.adjacentBridgeData ξ η a ha hη).bridge

@[simp] theorem adjacentBridge_incidence (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) :
    (P.adjacentBridge ξ η a ha hη).incidence = H.incidence := rfl

@[simp] theorem adjacentBridge_edges (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) :
    (P.adjacentBridge ξ η a ha hη).edges = insert a P.exterior := rfl

theorem adjacentBridge_subset (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) :
    (P.adjacentBridge ξ η a ha hη).edges ⊆ H.edges :=
  (P.adjacentBridgeData ξ η a ha hη).free_subset.trans (Finset.erase_subset e H.edges)

theorem adjacentBridge_card_lt (he : e ∈ H.edges) (ξ η : P.State) (a : E)
    (ha : a ∉ ξ.val) (hη : η.val = insert a ξ.val) :
    (P.adjacentBridge ξ η a ha hη).edges.card < H.edges.card :=
  (Finset.card_le_card (P.adjacentBridgeData ξ η a ha hη).free_subset).trans_lt
    (H.zeroChild_card_lt e he)

theorem adjacentBridge_family (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (ξ η : P.State) (a : E) (ha : a ∉ ξ.val) (hη : η.val = insert a ξ.val)
    (v : V) : (P.adjacentBridge ξ η a ha hη).signature v ∈ residualFamily F :=
  (P.adjacentBridgeData ξ η a ha hη).bridge_family F (H.zeroChild_family F hF e) v

theorem adjacentBridge_mem (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) : a ∈ (P.adjacentBridge ξ η a ha hη).edges :=
  (P.adjacentBridgeData ξ η a ha hη).changed_mem_bridge

theorem adjacentBridge_survives (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) : (P.adjacentBridge ξ η a ha hη).OneSurvives a :=
  (P.adjacentBridgeData ξ η a ha hη).bridge_one_survives

theorem adjacentBridge_lower_eq (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) :
    (P.adjacentBridgeData ξ η a ha hη).lowerExterior = P.exteriorInstance ξ := rfl

theorem adjacentBridge_upper_eq (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) :
    (P.adjacentBridgeData ξ η a ha hη).upperExterior = P.exteriorInstance η := by
  rcases η with ⟨η, hηstate⟩
  dsimp only at hη
  subst η
  rfl

/-- The adjacent exterior quotient is literally the bridge child quotient. -/
theorem adjacent_exterior_quotient (ξ η : P.State) (a : E) (ha : a ∉ ξ.val)
    (hη : η.val = insert a ξ.val) (z : E → ℂ) (x : E → ℝ) :
    ((P.exteriorInstance η).toInstance.complexPartition z /
      ((P.exteriorInstance η).toInstance.realPartition x : ℂ)) /
    ((P.exteriorInstance ξ).toInstance.complexPartition z /
      ((P.exteriorInstance ξ).toInstance.realPartition x : ℂ)) =
    (((P.adjacentBridge ξ η a ha hη).oneChild a (P.adjacentBridge_mem ξ η a ha hη)
      (P.adjacentBridge_survives ξ η a ha hη)).toInstance.complexPartition z /
      (((P.adjacentBridge ξ η a ha hη).oneChild a (P.adjacentBridge_mem ξ η a ha hη)
        (P.adjacentBridge_survives ξ η a ha hη)).toInstance.realPartition x : ℂ)) /
    (((P.adjacentBridge ξ η a ha hη).zeroChild a).toInstance.complexPartition z /
      (((P.adjacentBridge ξ η a ha hη).zeroChild a).toInstance.realPartition x : ℂ)) := by
  have h := (P.adjacentBridgeData ξ η a ha hη).exterior_quotient_eq_child_quotient z x
  rw [P.adjacentBridge_lower_eq, P.adjacentBridge_upper_eq] at h
  exact h

/-- Construct the analytic exterior logarithms and prove the full Hamming
response estimates from the strong-induction hypotheses on smaller instances. -/
theorem exists_inductive_exterior_logs (he : e ∈ H.edges) (F : Finset Signature)
    (hF : ∀ v, H.signature v ∈ residualFamily F) {R ε α : ℝ} (hα : 0 ≤ α)
    (p : ActivityPath H.edges R ε)
    (hsmallNZ : ∀ K : NormalizedInstance V E, K.incidence = H.incidence →
      K.edges ⊆ H.edges → K.edges.card < H.edges.card →
      (∀ v, K.signature v ∈ residualFamily F) →
      ∀ t ∈ ball (0 : ℂ) p.radius, K.toInstance.complexPartition (p.activity t) ≠ 0)
    (hsmallResponse : ∀ K : NormalizedInstance V E, K.incidence = H.incidence →
      ∀ hK : K.edges ⊆ H.edges, K.edges.card < H.edges.card →
      (∀ v, K.signature v ∈ residualFamily F) →
      ∀ a (ha : a ∈ K.edges) (hs : K.OneSurvives a),
      ResponseBound K a ha hs (p.restrict hK) α) :
    ∃ h : P.State → ℂ → ℂ,
      (∀ ξ, DifferentiableOn ℂ (h ξ) (ball 0 p.radius)) ∧
      (∀ ξ, h ξ 0 = 0) ∧
      (∀ ξ t, t ∈ ball 0 p.radius → Complex.exp (h ξ t) =
        (P.exteriorInstance ξ).toInstance.complexPartition (p.activity t) /
          ((P.exteriorInstance ξ).toInstance.realPartition p.base : ℂ)) ∧
      (∀ t ∈ ball 0 p.radius, ∀ ξ η,
        ‖h ξ t - h η t‖ ≤ α * subsetHam ξ.val η.val) ∧
      (∀ t ∈ ball 0 p.radius, ∀ ξ η,
        ‖h ξ t - h η t‖ ≤ P.shell.card * α) := by
  have hlogs : ∀ ξ : P.State, ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball 0 p.radius) ∧ L 0 = 0 ∧
      ∀ t ∈ ball 0 p.radius, Complex.exp (L t) =
        (P.exteriorInstance ξ).toInstance.complexPartition (p.activity t) /
          ((P.exteriorInstance ξ).toInstance.realPartition p.base : ℂ) := by
    intro ξ
    have hn := hsmallNZ (P.exteriorInstance ξ) rfl P.exterior_parent_subset
      (P.exterior_card_lt he) (P.exteriorInstance_family F hF ξ)
    have hd := (p.restrict P.exterior_parent_subset).instance_differentiable
      (P.exteriorInstance ξ).toInstance
    obtain ⟨L, hL0, hL, heL⟩ := ZeroFreeness.exists_normalized_log_on_ball
      (fun t => (P.exteriorInstance ξ).toInstance.complexPartition (p.activity t))
      p.radius_pos hd hn
    refine ⟨L, (fun t ht => (hL t ht).differentiableAt.differentiableWithinAt), hL0, ?_⟩
    intro t ht
    rw [heL t ht]
    congr 1
    exact (p.restrict P.exterior_parent_subset).instance_at_zero (P.exteriorInstance ξ).toInstance
  choose h hd hzero hexp using hlogs
  have hstep : ∀ t ∈ ball (0 : ℂ) p.radius, ∀ ξ η : P.State, ∀ a,
      a ∉ ξ.val → η.val = insert a ξ.val → ‖h η t - h ξ t‖ ≤ α := by
    intro t ht ξ η a ha hη
    have hR := hsmallResponse (P.adjacentBridge ξ η a ha hη) rfl
      (P.adjacentBridge_subset ξ η a ha hη) (P.adjacentBridge_card_lt he ξ η a ha hη)
      (P.adjacentBridge_family F hF ξ η a ha hη)
      a (P.adjacentBridge_mem ξ η a ha hη) (P.adjacentBridge_survives ξ η a ha hη)
    apply hR (fun s => h η s - h ξ s) ((hd η).sub (hd ξ))
      (by simp [hzero]) ?_ t ht
    intro s hs
    rw [Complex.exp_sub, hexp η s hs, hexp ξ s hs]
    exact P.adjacent_exterior_quotient ξ η a ha hη (p.activity s) p.base
  refine ⟨h, hd, hzero, hexp, ?_, ?_⟩
  · intro t ht ξ η
    exact P.response_lipschitz (fun ξ => h ξ t) (hstep t ht) ξ η
  · intro t ht ξ η
    exact P.response_oscillation (fun ξ => h ξ t) hα (hstep t ht) ξ η

end RootSeparator
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.InductiveExterior


/-! ===== transplanted module ZeroFreeness.Holant.CoefficientBounds ===== -/
section
set_option autoImplicit true


/-!
# Uniform bounds for actual Holant coefficients

Double counting selected incidences gives total selected degree twice the
number of selected edges in a simple graph.  A single finite-family growth
constant consequently bounds coefficients independently of isolated vertices
and of the total vertex count.
-/
namespace ZeroFreeness.Holant
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- Count selected incidences first by vertices and then by edges. -/
theorem sum_selectedDegree_eq (inc : E → V → Prop) (S : Finset E) :
    (∑ v, selectedDegree inc S v) =
      ∑ e ∈ S, (univ.filter fun v => inc e v).card := by
  simp only [selectedDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Each selected edge has two endpoints, so the total selected degree is
exactly twice the selected-edge count. -/
theorem sum_selectedDegree_eq_twice (inc : E → V → Prop) (S : Finset E)
    (htwo : ∀ e ∈ S, (univ.filter fun v => inc e v).card = 2) :
    (∑ v, selectedDegree inc S v) = 2 * S.card := by
  rw [sum_selectedDegree_eq]
  calc
    (∑ e ∈ S, (univ.filter fun v => inc e v).card) = ∑ _e ∈ S, 2 :=
      sum_congr rfl (fun e he => htwo e he)
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- The coefficient bound uses only the residual family and selected degree. -/
theorem signatureWeight_le_growthBound (F : Finset Signature)
    (inc : E → V → Prop) (g : V → Signature)
    (hg : ∀ v, g v ∈ residualFamily F) (S : Finset E) :
    signatureWeight inc (fun v => (g v).value) S ≤
      residualGrowthBound F ^ (∑ v, selectedDegree inc S v) := by
  unfold signatureWeight
  calc
    (∏ v, (g v).value (selectedDegree inc S v)) ≤
        ∏ v, residualGrowthBound F ^ selectedDegree inc S v :=
      prod_le_prod (fun v _ => (g v).nonneg _)
        (fun v _ => residual_value_le_pow_growthBound F (hg v) _)
    _ = residualGrowthBound F ^ (∑ v, selectedDegree inc S v) :=
      prod_pow_eq_pow_sum _ _ _

theorem signatureWeight_le_growthBound_twice (F : Finset Signature)
    (inc : E → V → Prop) (g : V → Signature)
    (hg : ∀ v, g v ∈ residualFamily F) (S : Finset E)
    (htwo : ∀ e ∈ S, (univ.filter fun v => inc e v).card = 2) :
    signatureWeight inc (fun v => (g v).value) S ≤
      residualGrowthBound F ^ (2 * S.card) := by
  simpa [sum_selectedDegree_eq_twice inc S htwo] using
    signatureWeight_le_growthBound F inc g hg S

theorem signatureWeight_le_growthBound_of_card (F : Finset Signature)
    (inc : E → V → Prop) (g : V → Signature)
    (hg : ∀ v, g v ∈ residualFamily F) (S : Finset E)
    (htwo : ∀ e ∈ S, (univ.filter fun v => inc e v).card = 2)
    {N : ℕ} (hN : S.card ≤ N) :
    signatureWeight inc (fun v => (g v).value) S ≤
      residualGrowthBound F ^ (2 * N) :=
  (signatureWeight_le_growthBound_twice F inc g hg S htwo).trans
    (pow_le_pow_right₀ (residualGrowthBound_one_le F) (by omega))

section Graph
variable [DecidableEq V]

/-- An actual simple-graph edge has exactly two different endpoints. -/
theorem graph_edge_two_endpoints (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (univ.filter fun v => graphIncidence e v).card = 2 := by
  rcases e with ⟨u, v⟩
  have huv : G.Adj u v := by simpa using he
  have hs : (univ.filter fun w => graphIncidence s(u, v) w) = {u, v} := by
    ext w
    simp [graphIncidence, Sym2.mem_iff]
  rw [hs, card_pair huv.ne]

theorem graph_sum_selectedDegree (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) :
    (∑ v, selectedDegree graphIncidence S v) = 2 * S.card :=
  sum_selectedDegree_eq_twice graphIncidence S
    (fun e he => graph_edge_two_endpoints G e (hS he))

/-- Uniform coefficient bounds for the exact graph polynomial. -/
theorem graph_signatureWeight_le (F : Finset Signature) (G : SimpleGraph V)
    (g : V → Signature) (hg : ∀ v, g v ∈ residualFamily F)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    signatureWeight graphIncidence (fun v => (g v).value) S ≤
      residualGrowthBound F ^ (2 * S.card) :=
  signatureWeight_le_growthBound_twice F graphIncidence g hg S
    (fun e he => graph_edge_two_endpoints G e (hS he))

theorem graph_signatureWeight_le_of_card (F : Finset Signature) (G : SimpleGraph V)
    (g : V → Signature) (hg : ∀ v, g v ∈ residualFamily F)
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) {N : ℕ}
    (hN : G.edgeFinset.card ≤ N) :
    signatureWeight graphIncidence (fun v => (g v).value) S ≤
      residualGrowthBound F ^ (2 * N) :=
  signatureWeight_le_growthBound_of_card F graphIncidence g hg S
    (fun e he => graph_edge_two_endpoints G e (hS he)) ((card_le_card hS).trans hN)

end Graph
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.CoefficientBounds


/-! ===== transplanted module ZeroFreeness.Holant.PolynomialStability ===== -/
section
set_option autoImplicit true


/-! Explicit uniform estimates for bounded multilinear local polynomials.
The constants depend on the number of variables and a coefficient bound,
and do not depend on the ambient graph or on positive lower activities. -/
namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
variable {E : Type*} [DecidableEq E]
set_option linter.unusedSectionVars false

theorem norm_monomial_le (s : Finset E) (z : E → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hz : ∀ e ∈ s, ‖z e‖ ≤ M) : ‖∏ e ∈ s, z e‖ ≤ M ^ s.card := by
  rw [norm_prod]
  calc
    ∏ e ∈ s, ‖z e‖ ≤ ∏ _e ∈ s, M :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) hz
    _ = M ^ s.card := by simp

/-- Telescoping a product gives a bound valid even when some factors vanish. -/
theorem norm_monomial_sub_le (s : Finset E) (z w : E → ℂ) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hz : ∀ e ∈ s, ‖z e‖ ≤ M) (hw : ∀ e ∈ s, ‖w e‖ ≤ M)
    (hd : ∀ e ∈ s, ‖z e - w e‖ ≤ δ) :
    ‖(∏ e ∈ s, z e) - ∏ e ∈ s, w e‖ ≤ s.card * δ * M ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hz' := hz e (Finset.mem_insert_self e s)
    have hd' := hd e (Finset.mem_insert_self e s)
    have ih' := ih (fun a ha => hz a (Finset.mem_insert_of_mem ha))
      (fun a ha => hw a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha))
    have hpw := norm_monomial_le s w (by linarith : 0 ≤ M)
      (fun a ha => hw a (Finset.mem_insert_of_mem ha))
    rw [Finset.prod_insert he, Finset.prod_insert he, Finset.card_insert_of_notMem he]
    have hid : z e * (∏ a ∈ s, z a) - w e * (∏ a ∈ s, w a) =
        z e * ((∏ a ∈ s, z a) - ∏ a ∈ s, w a) +
          (z e - w e) * (∏ a ∈ s, w a) := by ring
    rw [hid]
    have ht := norm_add_le
      (z e * ((∏ a ∈ s, z a) - ∏ a ∈ s, w a))
      ((z e - w e) * (∏ a ∈ s, w a))
    simp only [norm_mul] at ht
    have ht1 := mul_le_mul hz' ih' (norm_nonneg _) (by linarith : 0 ≤ M)
    have ht2 := mul_le_mul hd' hpw (norm_nonneg _) hδ
    have hp : 0 ≤ δ * M ^ s.card := mul_nonneg hδ (pow_nonneg (by linarith) _)
    have hm := mul_le_mul_of_nonneg_right hM hp
    push_cast
    rw [pow_succ]
    nlinarith

def multilinear (edges : Finset E) (c : Finset E → ℂ) (z : E → ℂ) : ℂ :=
  ∑ s ∈ edges.powerset, c s * ∏ e ∈ s, z e

/-- A common bound for every local polynomial with at most `N` variables. -/
def polynomialLipschitzConstant (N : ℕ) (B M : ℝ) : ℝ :=
  1 + 2 ^ N * B * N * M ^ N

theorem polynomialLipschitzConstant_pos (N : ℕ) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 < polynomialLipschitzConstant N B M := by
  unfold polynomialLipschitzConstant
  positivity

theorem multilinear_lipschitz (edges : Finset E) (c : Finset E → ℂ)
    (z w : E → ℂ) {N : ℕ} {B M δ : ℝ}
    (hN : edges.card ≤ N) (hB : 0 ≤ B) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hc : ∀ s ⊆ edges, ‖c s‖ ≤ B)
    (hz : ∀ e ∈ edges, ‖z e‖ ≤ M) (hw : ∀ e ∈ edges, ‖w e‖ ≤ M)
    (hd : ∀ e ∈ edges, ‖z e - w e‖ ≤ δ) :
    ‖multilinear edges c z - multilinear edges c w‖ ≤
      polynomialLipschitzConstant N B M * δ := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hterm : ∀ s ∈ edges.powerset,
      ‖c s * ((∏ e ∈ s, z e) - ∏ e ∈ s, w e)‖ ≤ B * N * δ * M ^ N := by
    intro s hs
    have hse := Finset.mem_powerset.mp hs
    have hsN := (Finset.card_le_card hse).trans hN
    have hm := norm_monomial_sub_le s z w hM hδ
      (fun e he => hz e (hse he)) (fun e he => hw e (hse he)) (fun e he => hd e (hse he))
    have hp := pow_le_pow_right₀ hM hsN
    have hsN' : (s.card : ℝ) ≤ N := by exact_mod_cast hsN
    have hc' := mul_le_mul (hc s hse) hm (norm_nonneg _) hB
    rw [norm_mul]
    calc
      ‖c s‖ * ‖(∏ e ∈ s, z e) - ∏ e ∈ s, w e‖
          ≤ B * (s.card * δ * M ^ s.card) := hc'
      _ ≤ B * (N * δ * M ^ N) := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact mul_le_mul (mul_le_mul_of_nonneg_right hsN' hδ) hp
          (pow_nonneg hM0 _) (mul_nonneg (Nat.cast_nonneg _) hδ)
      _ = _ := by ring
  have heq : multilinear edges c z - multilinear edges c w =
      ∑ s ∈ edges.powerset, c s * ((∏ e ∈ s, z e) - ∏ e ∈ s, w e) := by
    simp [multilinear, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ s ∈ edges.powerset, ‖c s * ((∏ e ∈ s, z e) - ∏ e ∈ s, w e)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ edges.powerset, B * N * δ * M ^ N := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ edges.card * (B * N * δ * M ^ N) := by simp
    _ ≤ (2 : ℝ) ^ N * (B * N * δ * M ^ N) := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hN)
      positivity
    _ ≤ polynomialLipschitzConstant N B M * δ := by
      unfold polynomialLipschitzConstant
      nlinarith

/-- Relative control needs only a lower bound at the real base, not positive
individual monomials. The all-zero monomial supplies that lower bound. -/
theorem multilinear_relative_stability (edges : Finset E) (c : Finset E → ℂ)
    (z w : E → ℂ) {N : ℕ} {B M δ η : ℝ}
    (hN : edges.card ≤ N) (hB : 0 ≤ B) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hc : ∀ s ⊆ edges, ‖c s‖ ≤ B)
    (hz : ∀ e ∈ edges, ‖z e‖ ≤ M) (hw : ∀ e ∈ edges, ‖w e‖ ≤ M)
    (hd : ∀ e ∈ edges, ‖z e - w e‖ ≤ δ)
    (hbase : 1 ≤ ‖multilinear edges c w‖)
    (hbudget : polynomialLipschitzConstant N B M * δ < η) :
    ‖multilinear edges c z / multilinear edges c w - 1‖ < η := by
  have hp : 0 < ‖multilinear edges c w‖ := lt_of_lt_of_le zero_lt_one hbase
  rw [div_sub_one (norm_pos_iff.mp hp), norm_div]
  have hbound := multilinear_lipschitz edges c z w hN hB hM hδ hc hz hw hd
  exact (div_le_self (norm_nonneg _) hbase).trans_lt (hbound.trans_lt hbudget)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.PolynomialStability


/-! ===== transplanted module ZeroFreeness.Holant.SeparatorCoefficients ===== -/
section
set_option autoImplicit true


/-!
# Bounded local polynomials in the Holant separator expansion

The inside coefficient is exactly the sum of ordinary Holant monomials
whose shell restriction equals the chosen shell assignment.  Consequently
its coefficients satisfy the same finite-family bound as the original
polynomial.  This supplies the uniform local perturbation constant without
an assumed enumeration of graph isomorphism classes.
-/
namespace ZeroFreeness.Holant
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E R : Type*} [Fintype V] [DecidableEq E]

/-- On every interior subset the removed exterior constants reproduce
exactly the original signature coefficient at the union with the shell. -/
theorem interior_signatureWeight_eq [Field R] (inc : E → V → Prop)
    (I O ξ A : Finset E) (f : V → ℕ → R) (hsep : EdgeSeparated inc I O)
    (hA : A ⊆ I) (hd : Disjoint ξ A) :
    signatureWeight inc (interiorSignature inc O ξ f) A =
      signatureWeight inc f (ξ ∪ A) := by
  unfold signatureWeight
  apply prod_congr rfl
  intro v _
  rw [selectedDegree_union inc ξ A hd]
  unfold interiorSignature
  split_ifs with hv
  · rw [inside_degree_zero inc I O A hsep hA v hv, add_zero]
  · rfl

/-- `D_ξ` is a sum of actual original monomials, with the shell held fixed. -/
theorem separatorCoefficient_eq_sum_weights [Field R] (inc : E → V → Prop)
    (I O ξ : Finset E) (f : V → ℕ → R) (z : E → R)
    (hsep : EdgeSeparated inc I O) (hd : Disjoint ξ I) :
    separatorCoefficient inc I O ξ f z =
      ∑ A ∈ I.powerset, weight inc f z (ξ ∪ A) := by
  unfold separatorCoefficient partition
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  have hsub := mem_powerset.mp hA
  have hd' := hd.mono_right hsub
  unfold weight
  rw [interior_signatureWeight_eq inc I O ξ A f hsep hsub hd', prod_union hd']
  ring

/-- Ordinary coefficients retained only for subsets with a prescribed shell. -/
def shellCoefficient (inc : E → V → Prop) (S ξ : Finset E)
    (f : V → ℕ → ℂ) (T : Finset E) : ℂ :=
  if T ∩ S = ξ then signatureWeight inc f T else 0

private theorem union_inter_shell_sepCoef (S I ξ A : Finset E) (hSI : Disjoint S I)
    (hξ : ξ ⊆ S) (hA : A ⊆ I) : (ξ ∪ A) ∩ S = ξ := by
  ext e
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨he | he, heS⟩
    · exact he
    · exact (disjoint_left.mp hSI heS (hA he)).elim
  · intro he
    exact ⟨Or.inl he, hξ he⟩

/-- The coefficient is an actual multilinear polynomial on the local
inside-plus-shell edge set. -/
theorem separatorCoefficient_eq_multilinear (inc : E → V → Prop)
    (I S O ξ : Finset E) (f : V → ℕ → ℂ) (z : E → ℂ)
    (hsep : EdgeSeparated inc I O) (hSI : Disjoint S I) (hξ : ξ ⊆ S) :
    separatorCoefficient inc I O ξ f z =
      multilinear (S ∪ I) (shellCoefficient inc S ξ f) z := by
  rw [separatorCoefficient_eq_sum_weights inc I O ξ f z hsep (hSI.mono_left hξ)]
  unfold multilinear
  rw [sum_powerset_union S I hSI]
  symm
  rw [sum_eq_single ξ]
  · apply sum_congr rfl
    intro A hA
    simp only [shellCoefficient, union_inter_shell_sepCoef S I ξ A hSI hξ (mem_powerset.mp hA),
      if_true, weight]
  · intro η hη hne
    apply sum_eq_zero
    intro A hA
    simp only [shellCoefficient,
      union_inter_shell_sepCoef S I η A hSI (mem_powerset.mp hη) (mem_powerset.mp hA),
      if_neg hne, zero_mul]
  · intro hnot
    exact (hnot (mem_powerset.mpr hξ)).elim

/-- Complex signature coefficients are casts of their nonnegative real values. -/
theorem signatureWeight_complex_norm (inc : E → V → Prop)
    (g : V → Signature) (T : Finset E) :
    ‖signatureWeight inc (fun v k => ((g v).value k : ℂ)) T‖ =
      signatureWeight inc (fun v => (g v).value) T := by
  have heq : signatureWeight inc (fun v k => ((g v).value k : ℂ)) T =
      ((signatureWeight inc (fun v => (g v).value) T : ℝ) : ℂ) := by
    simp [signatureWeight, Complex.ofReal_prod]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact prod_nonneg (fun v _ => (g v).nonneg _)

/-- Uniform bounds for each actual local shell coefficient. -/
theorem shellCoefficient_norm_le (F : Finset Signature) (inc : E → V → Prop)
    (g : V → Signature) (hg : ∀ v, g v ∈ residualFamily F)
    (S I ξ T : Finset E) (hT : T ⊆ S ∪ I)
    (htwo : ∀ e ∈ S ∪ I, (univ.filter fun v => inc e v).card = 2)
    {N : ℕ} (hN : (S ∪ I).card ≤ N) :
    ‖shellCoefficient inc S ξ (fun v k => ((g v).value k : ℂ)) T‖ ≤
      residualGrowthBound F ^ (2 * N) := by
  unfold shellCoefficient
  split_ifs
  · rw [signatureWeight_complex_norm]
    exact signatureWeight_le_growthBound_of_card F inc g hg T
      (fun e he => htwo e (hT he)) ((card_le_card hT).trans hN)
  · simp only [norm_zero]
    exact pow_nonneg (residualGrowthBound_nonneg F) _

/-- This is the graph-independent additive perturbation bound for `D_ξ`.
Only the local edge count, residual family and activity box enter K. -/
theorem separatorCoefficient_lipschitz (F : Finset Signature) (inc : E → V → Prop)
    (g : V → Signature) (hg : ∀ v, g v ∈ residualFamily F)
    (I S O ξ : Finset E) (hsep : EdgeSeparated inc I O)
    (hSI : Disjoint S I) (hξ : ξ ⊆ S)
    (htwo : ∀ e ∈ S ∪ I, (univ.filter fun v => inc e v).card = 2)
    (z w : E → ℂ) {N : ℕ} {M δ : ℝ} (hN : (S ∪ I).card ≤ N)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hz : ∀ e ∈ S ∪ I, ‖z e‖ ≤ M) (hw : ∀ e ∈ S ∪ I, ‖w e‖ ≤ M)
    (hd : ∀ e ∈ S ∪ I, ‖z e - w e‖ ≤ δ) :
    ‖separatorCoefficient inc I O ξ (fun v k => ((g v).value k : ℂ)) z -
      separatorCoefficient inc I O ξ (fun v k => ((g v).value k : ℂ)) w‖ ≤
      polynomialLipschitzConstant N (residualGrowthBound F ^ (2 * N)) M * δ := by
  rw [separatorCoefficient_eq_multilinear inc I S O ξ _ z hsep hSI hξ,
    separatorCoefficient_eq_multilinear inc I S O ξ _ w hsep hSI hξ]
  exact multilinear_lipschitz (S ∪ I) _ z w hN
    (pow_nonneg (residualGrowthBound_nonneg F) _) hM hδ
    (fun T hT => shellCoefficient_norm_le F inc g hg S I ξ T hT htwo hN) hz hw hd

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.SeparatorCoefficients


/-! ===== transplanted module ZeroFreeness.Holant.TransferParameters ===== -/
section
set_option autoImplicit true


/-! One choice of numerical budgets for the entire graph family. Looser
ball bounds and smaller radii simplify bookkeeping without changing the
nonnegative-polytube theorem. -/
namespace ZeroFreeness.Holant
noncomputable section

structure TransferParameters (D : ℕ) (A R C : ℝ) where
  layers : ℕ
  layers_pos : 0 < layers
  coupling_small : C / layers ≤ 1 / 64
  localSize : ℕ
  ball_bound : (D + 1) ^ layers ≤ localSize
  alpha : ℝ
  alpha_pos : 0 < alpha
  alpha_small : alpha ≤ 1 / 4
  oscillation_small : localSize * alpha ≤ 1 / 8
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_le_one : epsilon ≤ 1
  error_small : (2 : ℝ) ^ localSize *
    (polynomialLipschitzConstant localSize (A ^ (2 * localSize)) (R + 1) * epsilon) * (4 / 3) ≤ alpha / 16
  parent_small : A ^ 2 * epsilon * (4 / 3) < 1

theorem exists_transferParameters (D : ℕ) {A R C : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) :
    Nonempty (TransferParameters D A R C) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max (64 * C) 0)
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := (le_max_right _ _).trans_lt hL
    exact_mod_cast this
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL0
  have hCL : C / L ≤ 1 / 64 := by
    apply (div_le_iff₀ hLreal).mpr
    have := (le_max_left _ _).trans_lt hL
    linarith
  let N := (D + 1) ^ L
  let α : ℝ := 1 / (16 * ((N : ℝ) + 1))
  have hNp : 0 < (N : ℝ) + 1 := by positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hαeq : α * (16 * ((N : ℝ) + 1)) = 1 := by
    dsimp [α]
    exact div_mul_cancel₀ _ (by positivity)
  have hαsmall : α ≤ 1 / 4 := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hosc : (N : ℝ) * α ≤ 1 / 8 := by nlinarith
  let K := polynomialLipschitzConstant N (A ^ (2 * N)) (R + 1)
  have hK : 0 < K := polynomialLipschitzConstant_pos N (pow_nonneg hA _) (by linarith)
  let T : ℝ := 2 ^ N * K * (4 / 3)
  have hT : 0 < T := by dsimp [T]; positivity
  let ε := min 1 (min (α / (32 * T)) (1 / (4 * (A ^ 2 + 1))))
  have hε : 0 < ε := by
    apply lt_min zero_lt_one
    apply lt_min (div_pos hα (by positivity))
    positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεT : ε ≤ α / (32 * T) := (min_le_right _ _).trans (min_le_left _ _)
  have hεA : ε ≤ 1 / (4 * (A ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have herror : T * ε ≤ α / 16 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 32 * T)).mp hεT
    linarith
  have hparent : A ^ 2 * ε * (4 / 3) < 1 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 4 * (A ^ 2 + 1))).mp hεA
    nlinarith
  refine ⟨⟨L, hL0, hCL, N, le_rfl, α, hα, hαsmall, hosc, ε, hε, hε1, ?_, hparent⟩⟩
  change 2 ^ N * (K * ε) * (4 / 3) ≤ α / 16
  have heq : 2 ^ N * (K * ε) * (4 / 3) = T * ε := by dsimp [T]; ring
  rw [heq]
  exact herror

namespace TransferParameters
variable {D : ℕ} {A R C : ℝ}

def localErrorBound (p : TransferParameters D A R C) : ℝ :=
  polynomialLipschitzConstant p.localSize (A ^ (2 * p.localSize)) (R + 1) * p.epsilon

def totalErrorBound (p : TransferParameters D A R C) : ℝ :=
  (2 : ℝ) ^ p.localSize * p.localErrorBound * (4 / 3)

theorem localErrorBound_nonneg (p : TransferParameters D A R C)
    (hA : 0 ≤ A) (hR : 0 ≤ R) : 0 ≤ p.localErrorBound := by
  exact mul_nonneg (polynomialLipschitzConstant_pos p.localSize (pow_nonneg hA _)
    (by linarith)).le p.epsilon_pos.le

theorem totalErrorBound_nonneg (p : TransferParameters D A R C)
    (hA : 0 ≤ A) (hR : 0 ≤ R) : 0 ≤ p.totalErrorBound := by
  have := p.localErrorBound_nonneg hA hR
  unfold totalErrorBound
  positivity

theorem totalErrorBound_small (p : TransferParameters D A R C) : p.totalErrorBound ≤ 2 / 9 := by
  have h := p.error_small
  have ha := p.alpha_small
  change p.totalErrorBound ≤ p.alpha / 16 at h
  linarith

end TransferParameters
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.TransferParameters


/-! ===== transplanted module ZeroFreeness.Holant.SeparatorEstimates ===== -/
section
set_option autoImplicit true


/-! All numerical inputs for the separator transfer engine, derived from
actual local Holant coefficients, finite shell states and one common choice
of transfer parameters. -/
namespace ZeroFreeness.Holant
open Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E} (P : RootSeparator H e)

/-- Both root children retain the same finite residual family. -/
theorem child_family (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (b : Bool) (v : V) : (P.child he hs b).signature v ∈ residualFamily F := by
  cases b
  · exact H.zeroChild_family F hF e v
  · exact H.oneChild_family F hF e he hs v

theorem local_parent_subset : P.shell ∪ P.interior ⊆ H.edges :=
  Finset.union_subset
    (P.shell_subset.trans (Finset.erase_subset e H.edges))
    (P.interior_subset.trans (Finset.erase_subset e H.edges))

/-- Feasible shell states form a subset of the shell powerset. -/
theorem state_card_le_pow {N : ℕ} (hlocal : (P.shell ∪ P.interior).card ≤ N) :
    Fintype.card P.State ≤ 2 ^ N := by
  have hshell : P.shell.card ≤ N :=
    (Finset.card_le_card Finset.subset_union_left).trans hlocal
  have hs : P.states ⊆ P.shell.powerset := by
    intro ξ hξ
    exact Finset.mem_powerset.mpr (P.state_subset ⟨ξ, hξ⟩)
  calc
    Fintype.card P.State = P.states.card := Fintype.card_coe _
    _ ≤ P.shell.powerset.card := Finset.card_le_card hs
    _ = 2 ^ P.shell.card := Finset.card_powerset _
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hshell

/-- Bound the shell oscillation budget using the actual local edge count. -/
theorem shell_alpha_le {D : ℕ} {A R C : ℝ} (p : TransferParameters D A R C)
    (hlocal : (P.shell ∪ P.interior).card ≤ p.localSize) :
    P.shell.card * p.alpha ≤ 1 / 8 := by
  have hshell : P.shell.card ≤ p.localSize :=
    (Finset.card_le_card Finset.subset_union_left).trans hlocal
  have hcast : (P.shell.card : ℝ) ≤ p.localSize := by exact_mod_cast hshell
  exact (mul_le_mul_of_nonneg_right hcast p.alpha_pos.le).trans p.oscillation_small

/-- Summing the uniform local error over the feasible state space fits the
single graph-independent total-error budget. -/
theorem state_error_budget (F : Finset Signature) {D : ℕ} {R C : ℝ}
    (p : TransferParameters D (residualGrowthBound F) R C) (hR : 0 ≤ R)
    (hlocal : (P.shell ∪ P.interior).card ≤ p.localSize) :
    Fintype.card P.State * p.localErrorBound * (4 / 3) ≤ p.totalErrorBound := by
  have hcard : (Fintype.card P.State : ℝ) ≤ (2 : ℝ) ^ p.localSize := by
    exact_mod_cast P.state_card_le_pow hlocal
  have hβ := p.localErrorBound_nonneg (residualGrowthBound_nonneg F) hR
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hβ) (by norm_num)

/-- The actual separator coefficients satisfy the transfer engine's local
error bound at every point of the activity path. -/
theorem coefficient_path_error (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    {D : ℕ} {R C : ℝ} (p : TransferParameters D (residualGrowthBound F) R C)
    (hR : 0 ≤ R) (hlocal : (P.shell ∪ P.interior).card ≤ p.localSize)
    (htwo : ∀ a ∈ H.edges, (Finset.univ.filter fun v => H.incidence a v).card = 2)
    (path : ActivityPath H.edges R p.epsilon) (b : Bool) (ξ : P.State)
    (t : ℂ) (ht : t ∈ Metric.ball 0 path.radius) :
    ‖P.coefficientComplex he hs b ξ (path.activity t) -
      (P.coefficientReal he hs b ξ path.base : ℂ)‖ ≤ p.localErrorBound := by
  have hbase : ∀ a ∈ P.shell ∪ P.interior, ‖(path.base a : ℂ)‖ ≤ R + 1 := by
    intro a ha
    have hx := path.realBox a (P.local_parent_subset ha)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hactivity : ∀ a ∈ P.shell ∪ P.interior, ‖path.activity t a‖ ≤ R + 1 := by
    intro a ha
    have hparent := P.local_parent_subset ha
    have hx := path.realBox a hparent
    have hnear := path.near t ht a hparent
    have hnorm := norm_sub_norm_le (path.activity t a) (path.base a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] at hnorm
    linarith [hx.2, p.epsilon_le_one]
  rw [← P.coefficientComplex_ofReal he hs b ξ path.base]
  exact separatorCoefficient_lipschitz F H.incidence (P.child he hs b).signature
    (P.child_family he hs F hF b) P.interior P.shell P.exterior ξ.val
    P.separated P.shell_interior (P.state_subset ξ)
    (fun a ha => htwo a (P.local_parent_subset ha))
    (path.activity t) (fun a => (path.base a : ℂ)) hlocal
    (by linarith : 1 ≤ R + 1) p.epsilon_pos.le hactivity hbase
    (fun a ha => (path.near t ht a (P.local_parent_subset ha)).le)

/-- The estimates needed by the engine are available together from the
same parameter choice and the same actual root separator. -/
theorem separator_estimates (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    {D : ℕ} {R C : ℝ} (p : TransferParameters D (residualGrowthBound F) R C)
    (hR : 0 ≤ R) (hlocal : (P.shell ∪ P.interior).card ≤ p.localSize)
    (htwo : ∀ a ∈ H.edges, (Finset.univ.filter fun v => H.incidence a v).card = 2)
    (path : ActivityPath H.edges R p.epsilon) :
    Fintype.card P.State ≤ 2 ^ p.localSize ∧
    (∀ b ξ t, t ∈ Metric.ball 0 path.radius →
      ‖P.coefficientComplex he hs b ξ (path.activity t) -
        (P.coefficientReal he hs b ξ path.base : ℂ)‖ ≤ p.localErrorBound) ∧
    Fintype.card P.State * p.localErrorBound * (4 / 3) ≤ p.totalErrorBound ∧
    P.shell.card * p.alpha ≤ 1 / 8 :=
  ⟨P.state_card_le_pow hlocal,
    fun b ξ t ht => P.coefficient_path_error he hs F hF p hR hlocal htwo path b ξ t ht,
    P.state_error_budget F p hR hlocal, P.shell_alpha_le p hlocal⟩

end RootSeparator
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.SeparatorEstimates


/-! ===== transplanted module ZeroFreeness.Analysis.PaperComplexAverage ===== -/
section
set_option autoImplicit true


/-!
# The complex-average lemma with oscillation and Wasserstein hypotheses

This module proves the finite-law form of `lem:cavg` in `main.tex`.
Only the oscillation of the common response is assumed small. A common
center is subtracted before using the principal logarithm; the resulting
logarithmic difference exponentiates to the original quotient.

The transportation cost `d` may be any finite real cost. In the paper it
is the metric distance, and in the Potts application it is Hamming distance.
-/

namespace ZeroFreeness

open scoped BigOperators
open PottsCI PottsCI.FinDist

noncomputable section

variable {S : Type*} [Fintype S]

/-- A finite probability law supplies a point at which to center a response. -/
theorem nonempty_of_finDist (μ : FinDist S) : Nonempty S := by
  classical
  by_cases hs : Nonempty S
  · exact hs
  · let : IsEmpty S := ⟨fun x => hs ⟨x⟩⟩
    have h := μ.sum_one
    simp at h

/-- Explicit logarithm of the ratio, using one common response center.

Under the bounds in `paper_complex_average_with_anchor`, each argument of
`Complex.log` lies in the third disk about one, so no branch cut is crossed.
-/
def centeredAverageLogRatio (μ ν : FinDist S) (h η η' : S → ℂ) (anchor : S) : ℂ :=
  Complex.log (expectComplex μ (fun x => Complex.exp (h x - h anchor + η x))) -
    Complex.log (expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)))

/-- Centering an exponent multiplies its original expectation by one common
nonzero exponential factor. -/
theorem expectComplex_exp_center (μ : FinDist S) (h η : S → ℂ) (a : ℂ) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) =
      Complex.exp a * expectComplex μ (fun x => Complex.exp (h x - a + η x)) := by
  have hc := complexAverage_exp_add_const μ.w (fun x => h x - a + η x) a
  change complexAverage μ.w (fun x => Complex.exp (h x + η x)) =
    Complex.exp a * complexAverage μ.w (fun x => Complex.exp (h x - a + η x))
  convert hc using 1
  congr 1
  funext x
  congr 1
  ring

/-- The paper's complex-average lemma, with any chosen common anchor.

It proves nonvanishing of both original averages, the exponential identity
for an explicit logarithm of their ratio, and the `2 A W₁ + 4 δ` norm bound.
No optimal-coupling existence theorem is assumed: the imported comparison
passes from arbitrary coupling costs to their infimum.
-/
theorem paper_complex_average_with_anchor (μ ν : FinDist S)
    (h η η' : S → ℂ) (d : S → S → ℝ) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : δ ∈ Set.Icc 0 (1 / 8 : ℝ))
    (hlip : ∀ x y, ‖h x - h y‖ ≤ A * d x y)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ) (anchor : S) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) ≠ 0 ∧
    expectComplex ν (fun x => Complex.exp (h x + η' x)) ≠ 0 ∧
    Complex.exp (centeredAverageLogRatio μ ν h η η' anchor) =
      expectComplex μ (fun x => Complex.exp (h x + η x)) /
        expectComplex ν (fun x => Complex.exp (h x + η' x)) ∧
    ‖centeredAverageLogRatio μ ν h η η' anchor‖ ≤ 2 * A * W d μ ν + 4 * δ := by
  have hu : ∀ x, ‖h x - h anchor + η x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η x)
    have hh := hosc x anchor
    have he := hη x
    have hd := hδ.2
    linarith
  have hv : ∀ x, ‖h x - h anchor + η' x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η' x)
    have hh := hosc x anchor
    have he := hη' x
    have hd := hδ.2
    linarith
  have hμ : expectComplex μ (fun x => Complex.exp (h x - h anchor + η x)) ≠ 0 :=
    complexAverage_exp_ne_zero μ.w μ.nonneg μ.sum_one _ hu
  have hν : expectComplex ν (fun x => Complex.exp (h x - h anchor + η' x)) ≠ 0 :=
    complexAverage_exp_ne_zero ν.w ν.nonneg ν.sum_one _ hv
  have hcμ := expectComplex_exp_center μ h η (h anchor)
  have hcν := expectComplex_exp_center ν h η' (h anchor)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcμ]
    exact mul_ne_zero (Complex.exp_ne_zero _) hμ
  · rw [hcν]
    exact mul_ne_zero (Complex.exp_ne_zero _) hν
  · rw [centeredAverageLogRatio, Complex.exp_sub, Complex.exp_log hμ, Complex.exp_log hν]
    rw [hcμ, hcν, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  · apply complex_average_comparison_W (μ := μ) (ν := ν)
      (fun x => h x - h anchor) η (fun x => h x - h anchor) η' d hA δ hδ.2
      (fun x => hosc x anchor) (fun x => hosc x anchor) hη hη'
    intro x y
    have heq : (h x - h anchor) - (h y - h anchor) = h x - h y := by ring
    rw [heq]
    exact hlip x y

/-- The full finite-law conclusion of the paper's complex-average lemma.

The witness is the centered logarithmic difference defined above. Existence
of an anchor is derived from the probability law, so no nonemptiness
assumption on the finite space is added to the paper's hypotheses.
-/
theorem paper_complex_average (μ ν : FinDist S)
    (h η η' : S → ℂ) (d : S → S → ℝ) {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : δ ∈ Set.Icc 0 (1 / 8 : ℝ))
    (hlip : ∀ x y, ‖h x - h y‖ ≤ A * d x y)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ) :
    expectComplex μ (fun x => Complex.exp (h x + η x)) ≠ 0 ∧
    expectComplex ν (fun x => Complex.exp (h x + η' x)) ≠ 0 ∧
    ∃ L : ℂ,
      Complex.exp L = expectComplex μ (fun x => Complex.exp (h x + η x)) /
        expectComplex ν (fun x => Complex.exp (h x + η' x)) ∧
      ‖L‖ ≤ 2 * A * W d μ ν + 4 * δ := by
  let anchor := Classical.choice (nonempty_of_finDist μ)
  obtain ⟨hμ, hν, hexp, hnorm⟩ := paper_complex_average_with_anchor μ ν h η η' d
    hA hδ hlip hosc hη hη' anchor
  exact ⟨hμ, hν, centeredAverageLogRatio μ ν h η η' anchor, hexp, hnorm⟩

/-- The logarithmic difference along simultaneous scaling of all exponents. -/
def scaledCenteredAverageLogRatio (μ ν : FinDist S) (h η η' : S → ℂ)
    (anchor : S) (z : ℂ) : ℂ :=
  Complex.log (expectComplex μ
    (fun x => Complex.exp (z * (h x - h anchor + η x)))) -
  Complex.log (expectComplex ν
    (fun x => Complex.exp (z * (h x - h anchor + η' x))))

/-- The constructed branch starts at zero when the exponents are zero. -/
@[simp] theorem scaledCenteredAverageLogRatio_zero (μ ν : FinDist S)
    (h η η' : S → ℂ) (anchor : S) :
    scaledCenteredAverageLogRatio μ ν h η η' anchor 0 = 0 := by
  simp [scaledCenteredAverageLogRatio]

/-- At the end of the scaling path this is the logarithm used in the bound. -/
@[simp] theorem scaledCenteredAverageLogRatio_one (μ ν : FinDist S)
    (h η η' : S → ℂ) (anchor : S) :
    scaledCenteredAverageLogRatio μ ν h η η' anchor 1 =
      centeredAverageLogRatio μ ν h η η' anchor := by
  simp [scaledCenteredAverageLogRatio, centeredAverageLogRatio]

/-- The logarithm used in the paper is obtained by continuous (indeed complex
differentiable) continuation under simultaneous scaling from zero.

The real interpolation interval `[0,1]` lies in this closed unit disk.
-/
theorem differentiableOn_scaledCenteredAverageLogRatio (μ ν : FinDist S)
    (h η η' : S → ℂ) (anchor : S) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ) :
    DifferentiableOn ℂ (scaledCenteredAverageLogRatio μ ν h η η' anchor)
      (Metric.closedBall (0 : ℂ) 1) := by
  have hdiff (w : S → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1 / 4) (π : FinDist S) :
      DifferentiableOn ℂ
        (fun z => Complex.log (expectComplex π (fun x => Complex.exp (z * w x))))
        (Metric.closedBall (0 : ℂ) 1) := by
    apply differentiableOn_log_complexAverage_exp π.w π.nonneg π.sum_one
      (fun x z => z * w x) (Metric.closedBall (0 : ℂ) 1)
    · intro x
      exact ((differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const
        (w x)).differentiableOn
    · intro z hz x
      have hz' : ‖z‖ ≤ (1 : ℝ) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      rw [norm_mul]
      have hm := mul_le_mul hz' (hw x) (norm_nonneg (w x)) zero_le_one
      simpa using hm
  have hu : ∀ x, ‖h x - h anchor + η x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η x)
    have hh := hosc x anchor
    have he := hη x
    linarith
  have hv : ∀ x, ‖h x - h anchor + η' x‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have h := norm_add_le (h x - h anchor) (η' x)
    have hh := hosc x anchor
    have he := hη' x
    linarith
  exact (hdiff _ hu μ).sub (hdiff _ hv ν)

/-- At every point of the scaling disk, the continued logarithm exponentiates
to the ratio of the corresponding original, uncentered averages. -/
theorem exp_scaledCenteredAverageLogRatio (μ ν : FinDist S)
    (h η η' : S → ℂ) (anchor : S) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hosc : ∀ x y, ‖h x - h y‖ ≤ (1 / 8 : ℝ))
    (hη : ∀ x, ‖η x‖ ≤ δ) (hη' : ∀ x, ‖η' x‖ ≤ δ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Complex.exp (scaledCenteredAverageLogRatio μ ν h η η' anchor z) =
      expectComplex μ (fun x => Complex.exp (z * (h x + η x))) /
        expectComplex ν (fun x => Complex.exp (z * (h x + η' x))) := by
  have hbound (e : S → ℂ) (he : ∀ x, ‖e x‖ ≤ δ) :
      ∀ x, ‖z * (h x - h anchor + e x)‖ ≤ (1 / 4 : ℝ) := by
    intro x
    have hn := norm_add_le (h x - h anchor) (e x)
    have ho := hosc x anchor
    have hp := he x
    have hq : ‖h x - h anchor + e x‖ ≤ (1 / 4 : ℝ) := by linarith
    rw [norm_mul]
    have hm := mul_le_mul hz hq (norm_nonneg _) zero_le_one
    simpa using hm
  have hfactor (π : FinDist S) (e : S → ℂ) :
      expectComplex π (fun x => Complex.exp (z * (h x + e x))) =
        Complex.exp (z * h anchor) *
          expectComplex π (fun x => Complex.exp (z * (h x - h anchor + e x))) := by
    calc
      _ = expectComplex π
          (fun x => Complex.exp (z * (h x - h anchor + e x) + z * h anchor)) := by
        congr 1
        funext x
        congr 1
        ring
      _ = _ := complexAverage_exp_add_const π.w _ _
  have hμ : expectComplex μ
      (fun x => Complex.exp (z * (h x - h anchor + η x))) ≠ 0 :=
    complexAverage_exp_ne_zero μ.w μ.nonneg μ.sum_one _ (hbound η hη)
  have hν : expectComplex ν
      (fun x => Complex.exp (z * (h x - h anchor + η' x))) ≠ 0 :=
    complexAverage_exp_ne_zero ν.w ν.nonneg ν.sum_one _ (hbound η' hη')
  rw [scaledCenteredAverageLogRatio, Complex.exp_sub, Complex.exp_log hμ, Complex.exp_log hν,
    hfactor μ η, hfactor ν η', mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

end

end ZeroFreeness


end -- module ZeroFreeness.Analysis.PaperComplexAverage


/-! ===== transplanted module ZeroFreeness.Holant.Analytic ===== -/
section
set_option autoImplicit true


/-!
# The analytic estimates in the Holant induction

The shell error is additive. In particular no local coefficient at the
real base point is divided by: that coefficient can vanish at zero edge
activities. These lemmas prove the quantitative analytic step; the graph
separator and recursive coupling must supply their explicitly stated inputs.
-/

namespace ZeroFreeness.Holant

open PottsCI PottsCI.FinDist
noncomputable section

variable {S : Type*} [Fintype S]

def exponentialAverage (μ : FinDist S) (h : S → ℂ) : ℂ :=
  expectComplex μ (fun s => Complex.exp (h s))

theorem exponentialAverage_center (μ : FinDist S) (h : S → ℂ) (b : S) :
    exponentialAverage μ h = Complex.exp (h b) *
      expectComplex μ (fun s => Complex.exp (h s - h b)) := by
  simpa [exponentialAverage] using expectComplex_exp_center μ h (fun _ => 0) (h b)

theorem exponentialAverage_center_bound (μ : FinDist S) (h : S → ℂ) (b : S)
    (hh : ∀ s, ‖h s - h b‖ ≤ (1 / 8 : ℝ)) :
    ‖exponentialAverage μ h / Complex.exp (h b) - 1‖ ≤ (1 / 3 : ℝ) := by
  rw [exponentialAverage_center μ h b, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  exact norm_complexAverage_exp_sub_one_le μ.w μ.nonneg μ.sum_one _
    (fun s => (hh s).trans (by norm_num))

theorem exponentialAverage_lower (μ : FinDist S) (h : S → ℂ) (b : S)
    (hh : ∀ s, ‖h s - h b‖ ≤ (1 / 8 : ℝ)) :
    (2 / 3 : ℝ) * ‖Complex.exp (h b)‖ ≤ ‖exponentialAverage μ h‖ := by
  have hbound := exponentialAverage_center_bound μ h b hh
  have ht := norm_sub_norm_le (1 : ℂ) (exponentialAverage μ h / Complex.exp (h b))
  rw [norm_one, norm_sub_rev, norm_div] at ht
  have hp : 0 < ‖Complex.exp (h b)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hr : (2 / 3 : ℝ) ≤ ‖exponentialAverage μ h‖ / ‖Complex.exp (h b)‖ := by
    linarith
  exact (le_div_iff₀ hp).mp hr

theorem exponentialAverage_ne_zero (μ : FinDist S) (h : S → ℂ) (b : S)
    (hh : ∀ s, ‖h s - h b‖ ≤ (1 / 8 : ℝ)) : exponentialAverage μ h ≠ 0 := by
  have hp : 0 < ‖Complex.exp (h b)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hl := exponentialAverage_lower μ h b hh
  exact norm_pos_iff.mp (by linarith)

theorem relative_shell_error_le (μ : FinDist S) (h : S → ℂ) (b : S)
    (hh : ∀ s, ‖h s - h b‖ ≤ (1 / 8 : ℝ))
    (E : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ‖E‖ ≤ δ * ‖Complex.exp (h b)‖) :
    ‖E / exponentialAverage μ h‖ ≤ (3 / 2 : ℝ) * δ := by
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (exponentialAverage_ne_zero μ h b hh))).mpr
  have hl := mul_le_mul_of_nonneg_left (exponentialAverage_lower μ h b hh)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hδ)
  nlinarith

theorem norm_log_one_add_le (u : ℂ) (hu : ‖u‖ ≤ (1 / 3 : ℝ)) :
    ‖Complex.log (1 + u)‖ ≤ (3 / 2 : ℝ) * ‖u‖ := by
  have h := norm_log_sub_log_le_three_halves (1 + u) 1
    (by simpa using hu) (by norm_num)
  simpa using h

theorem one_add_ne_zero (u : ℂ) (hu : ‖u‖ ≤ (1 / 3 : ℝ)) : 1 + u ≠ 0 := by
  intro hz
  have he : u = -1 := by linear_combination hz
  rw [he] at hu
  norm_num at hu

/-- The explicit corrected branch, with numerator law first. -/
def additiveResponseLog (μ ν : FinDist S) (h : S → ℂ) (b : S) (E F : ℂ) : ℂ :=
  centeredAverageLogRatio μ ν h (fun _ => 0) (fun _ => 0) b +
    Complex.log (1 + E / exponentialAverage μ h) -
    Complex.log (1 + F / exponentialAverage ν h)

/-- Additive local errors preserve both averages and give the response
bound `2 A W + 9 δ / 2`. The reference exponential need not be small. -/
theorem additive_response (μ ν : FinDist S) (h : S → ℂ) (b : S)
    (d : S → S → ℝ) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hδsmall : δ ≤ 2 / 9)
    (hlip : ∀ s t, ‖h s - h t‖ ≤ A * d s t)
    (hosc : ∀ s t, ‖h s - h t‖ ≤ (1 / 8 : ℝ))
    (E F : ℂ) (hE : ‖E‖ ≤ δ * ‖Complex.exp (h b)‖)
    (hF : ‖F‖ ≤ δ * ‖Complex.exp (h b)‖) :
    exponentialAverage μ h + E ≠ 0 ∧ exponentialAverage ν h + F ≠ 0 ∧
    Complex.exp (additiveResponseLog μ ν h b E F) =
      (exponentialAverage μ h + E) / (exponentialAverage ν h + F) ∧
    ‖additiveResponseLog μ ν h b E F‖ ≤ 2 * A * W d μ ν + (9 / 2) * δ := by
  have hμ := exponentialAverage_ne_zero μ h b (fun s => hosc s b)
  have hν := exponentialAverage_ne_zero ν h b (fun s => hosc s b)
  have hu := relative_shell_error_le μ h b (fun s => hosc s b) E hδ hE
  have hv := relative_shell_error_le ν h b (fun s => hosc s b) F hδ hF
  have hu' : ‖E / exponentialAverage μ h‖ ≤ (1 / 3 : ℝ) := by linarith
  have hv' : ‖F / exponentialAverage ν h‖ ≤ (1 / 3 : ℝ) := by linarith
  have hmu := one_add_ne_zero _ hu'
  have hnv := one_add_ne_zero _ hv'
  have hfμ : exponentialAverage μ h + E =
      exponentialAverage μ h * (1 + E / exponentialAverage μ h) := by field_simp
  have hfν : exponentialAverage ν h + F =
      exponentialAverage ν h * (1 + F / exponentialAverage ν h) := by field_simp
  have hav := paper_complex_average_with_anchor μ ν h (fun _ => 0) (fun _ => 0) d
    hA (δ := 0) (by norm_num) hlip hosc (by simp) (by simp) b
  refine ⟨by rw [hfμ]; exact mul_ne_zero hμ hmu,
    by rw [hfν]; exact mul_ne_zero hν hnv, ?_, ?_⟩
  · rw [additiveResponseLog, Complex.exp_sub, Complex.exp_add, Complex.exp_log hmu,
      Complex.exp_log hnv, hav.2.2.1]
    simp only [add_zero]
    change exponentialAverage μ h / exponentialAverage ν h * _ / _ = _
    rw [hfμ, hfν]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · have hl := norm_log_one_add_le _ hu'
    have hr := norm_log_one_add_le _ hv'
    have hbase := hav.2.2.2
    have ht := norm_sub_le
      (centeredAverageLogRatio μ ν h (fun _ => 0) (fun _ => 0) b +
        Complex.log (1 + E / exponentialAverage μ h))
      (Complex.log (1 + F / exponentialAverage ν h))
    have ht' := norm_add_le
      (centeredAverageLogRatio μ ν h (fun _ => 0) (fun _ => 0) b)
      (Complex.log (1 + E / exponentialAverage μ h))
    change ‖_ + _ - _‖ ≤ _
    linarith

/-- A concrete budget closes the shell response with strict slack. -/
theorem additive_response_closes (μ ν : FinDist S) (h : S → ℂ) (b : S)
    (d : S → S → ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hδsmall : δ ≤ 2 / 9) (hδbudget : δ ≤ α / 16)
    (hW : W d μ ν ≤ 1 / 64)
    (hlip : ∀ s t, ‖h s - h t‖ ≤ α * d s t)
    (hosc : ∀ s t, ‖h s - h t‖ ≤ (1 / 8 : ℝ))
    (E F : ℂ) (hE : ‖E‖ ≤ δ * ‖Complex.exp (h b)‖)
    (hF : ‖F‖ ≤ δ * ‖Complex.exp (h b)‖) :
    ‖additiveResponseLog μ ν h b E F‖ < α := by
  have h := (additive_response μ ν h b d hα.le hδ hδsmall hlip hosc E F hE hF).2.2.2
  have hw' := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * α)
  linarith

/-- The final edge recursion is nonzero under the response bound. The
activity may have base value zero, and the two real child values enter
only through their normalized ratio `r ∈ [0,1]`. -/
theorem edge_factor_ne_zero {a x r : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hr : r ∈ Set.Icc 0 1) (z ℓ : ℂ) (hℓ : ‖ℓ‖ ≤ (1 / 4 : ℝ))
    (hsmall : a * ‖z - (x : ℂ)‖ * (4 / 3) < 1) :
    1 + (a : ℂ) * z * r * Complex.exp ℓ ≠ 0 := by
  have he := norm_exp_sub_one_le_third ℓ hℓ
  have hexp : ‖Complex.exp ℓ‖ ≤ (4 / 3 : ℝ) := by
    have ht := norm_sub_norm_le (Complex.exp ℓ) (1 : ℂ)
    norm_num at ht
    linarith
  have hre : 0 ≤ (Complex.exp ℓ).re := by
    have ht := Complex.re_le_norm (1 - Complex.exp ℓ)
    rw [norm_sub_rev] at ht
    simp only [Complex.sub_re, Complex.one_re] at ht
    linarith
  have hbase : 1 ≤ (1 + (a : ℂ) * x * r * Complex.exp ℓ).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg ha hx) hr.1) hre)
  have herr : ‖(a : ℂ) * (z - (x : ℂ)) * r * Complex.exp ℓ‖ < 1 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hr.1]
    calc
      a * ‖z - (x : ℂ)‖ * r * ‖Complex.exp ℓ‖
          ≤ a * ‖z - (x : ℂ)‖ * 1 * (4 / 3) := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hr.2 (mul_nonneg ha (norm_nonneg _)))
              hexp (norm_nonneg _) (by positivity)
      _ < 1 := by simpa using hsmall
  intro hz
  have hid : (1 + (a : ℂ) * x * r * Complex.exp ℓ) +
      (a : ℂ) * (z - (x : ℂ)) * r * Complex.exp ℓ = 0 := by
    linear_combination hz
  have hidre := congrArg Complex.re hid
  have hb := Complex.re_le_norm (-((a : ℂ) * (z - (x : ℂ)) * r * Complex.exp ℓ))
  rw [Complex.neg_re, norm_neg] at hb
  simp only [Complex.add_re, Complex.zero_re, Complex.one_re] at hidre hbase
  linarith

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Analytic


/-! ===== transplanted module ZeroFreeness.Holant.AnalyticContinuation ===== -/
section
set_option autoImplicit true


/-! Analytic continuation of the additive-error shell comparison. The
normalization is in the actual complex interpolation parameter. -/
namespace ZeroFreeness.Holant
open PottsCI PottsCI.FinDist Set Metric
noncomputable section
variable {S : Type*} [Fintype S]

theorem exponentialAverage_differentiable (μ : FinDist S) (h : S → ℂ → ℂ)
    (D : Set ℂ) (hh : ∀ s, DifferentiableOn ℂ (h s) D) :
    DifferentiableOn ℂ (fun z => exponentialAverage μ (fun s => h s z)) D := by
  unfold exponentialAverage expectComplex
  exact DifferentiableOn.fun_sum fun s _ => (hh s).cexp.const_mul (μ.w s : ℂ)

theorem centeredLog_differentiable (μ ν : FinDist S) (h : S → ℂ → ℂ) (b : S)
    (D : Set ℂ) (hh : ∀ s, DifferentiableOn ℂ (h s) D)
    (hosc : ∀ z ∈ D, ∀ s t, ‖h s z - h t z‖ ≤ (1 / 8 : ℝ)) :
    DifferentiableOn ℂ
      (fun z => centeredAverageLogRatio μ ν (fun s => h s z) (fun _ => 0) (fun _ => 0) b) D := by
  have hd (π : FinDist S) : DifferentiableOn ℂ
      (fun z => Complex.log (expectComplex π (fun s => Complex.exp (h s z - h b z)))) D := by
    apply differentiableOn_log_complexAverage_exp π.w π.nonneg π.sum_one
    · intro s
      exact (hh s).sub (hh b)
    · intro z hz s
      exact (hosc z hz s b).trans (by norm_num)
  simp only [centeredAverageLogRatio, add_zero]
  apply DifferentiableOn.sub
  · exact hd μ
  · exact hd ν

theorem additiveResponseLog_differentiable (μ ν : FinDist S) (h : S → ℂ → ℂ) (b : S)
    (E F : ℂ → ℂ) (D : Set ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 2 / 9)
    (hh : ∀ s, DifferentiableOn ℂ (h s) D)
    (hE : DifferentiableOn ℂ E D) (hF : DifferentiableOn ℂ F D)
    (hosc : ∀ z ∈ D, ∀ s t, ‖h s z - h t z‖ ≤ (1 / 8 : ℝ))
    (hbE : ∀ z ∈ D, ‖E z‖ ≤ δ * ‖Complex.exp (h b z)‖)
    (hbF : ∀ z ∈ D, ‖F z‖ ≤ δ * ‖Complex.exp (h b z)‖) :
    DifferentiableOn ℂ (fun z => additiveResponseLog μ ν (fun s => h s z) b (E z) (F z)) D := by
  have hc (π : FinDist S) (K : ℂ → ℂ) (hK : DifferentiableOn ℂ K D)
      (hbK : ∀ z ∈ D, ‖K z‖ ≤ δ * ‖Complex.exp (h b z)‖) :
      DifferentiableOn ℂ (fun z => Complex.log
        (1 + K z / exponentialAverage π (fun s => h s z))) D := by
    apply DifferentiableOn.clog
    · exact (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) D).add
        (hK.div (exponentialAverage_differentiable π h D hh)
        (fun z hz => exponentialAverage_ne_zero π (fun s => h s z) b (fun s => hosc z hz s b)))
    · intro z hz
      apply mem_slitPlane_of_norm_sub_one_le_third
      simp only [add_sub_cancel_left]
      have hb := relative_shell_error_le π (fun s => h s z) b (fun s => hosc z hz s b)
        (K z) hδ (hbK z hz)
      linarith
  exact ((centeredLog_differentiable μ ν h b D hh hosc).add (hc μ E hE hbE)).sub
    (hc ν F hF hbF)

theorem additiveResponseLog_zero (μ ν : FinDist S) (h : S → ℂ) (b : S)
    (hh : ∀ s, h s = 0) : additiveResponseLog μ ν h b 0 0 = 0 := by
  simp [additiveResponseLog, centeredAverageLogRatio, hh]

/-- The actual continued logarithm inherits the shell estimate: uniqueness
discharges all branch choices, including when an activity is zero. -/
theorem continued_additive_response (μ ν : FinDist S) (h : S → ℂ → ℂ) (b : S)
    (E F L : ℂ → ℂ) (d : S → S → ℝ) {c : ℂ} {r α δ : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 2 / 9)
    (hδbudget : δ ≤ α / 16) (hW : W d μ ν ≤ 1 / 64)
    (hh : ∀ s, DifferentiableOn ℂ (h s) (ball c r))
    (hE : DifferentiableOn ℂ E (ball c r)) (hF : DifferentiableOn ℂ F (ball c r))
    (hL : DifferentiableOn ℂ L (ball c r))
    (hh0 : ∀ s, h s c = 0) (hE0 : E c = 0) (hF0 : F c = 0) (hL0 : L c = 0)
    (hlip : ∀ z ∈ ball c r, ∀ s t, ‖h s z - h t z‖ ≤ α * d s t)
    (hosc : ∀ z ∈ ball c r, ∀ s t, ‖h s z - h t z‖ ≤ (1 / 8 : ℝ))
    (hbE : ∀ z ∈ ball c r, ‖E z‖ ≤ δ * ‖Complex.exp (h b z)‖)
    (hbF : ∀ z ∈ ball c r, ‖F z‖ ≤ δ * ‖Complex.exp (h b z)‖)
    (hexp : ∀ z ∈ ball c r, Complex.exp (L z) =
      (exponentialAverage μ (fun s => h s z) + E z) /
      (exponentialAverage ν (fun s => h s z) + F z)) :
    ∀ z ∈ ball c r, ‖L z‖ < α := by
  have heq : EqOn L (fun z => additiveResponseLog μ ν (fun s => h s z) b (E z) (F z))
      (ball c r) := by
    apply logs_eq_on_ball_of_exp_eq hr L _ hL
      (additiveResponseLog_differentiable μ ν h b E F (ball c r) hδ hδsmall hh hE hF hosc hbE hbF)
    · intro z hz
      exact (hexp z hz).trans ((additive_response μ ν (fun s => h s z) b d hα.le hδ
        hδsmall (hlip z hz) (hosc z hz) (E z) (F z) (hbE z hz) (hbF z hz)).2.2.1.symm)
    · rw [hL0, hE0, hF0, additiveResponseLog_zero μ ν (fun s => h s c) b hh0]
  intro z hz
  rw [heq hz]
  exact additive_response_closes μ ν (fun s => h s z) b d hα hδ hδsmall hδbudget hW
    (hlip z hz) (hosc z hz) (E z) (F z) (hbE z hz) (hbF z hz)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.AnalyticContinuation


/-! ===== transplanted module ZeroFreeness.Holant.SeparatorResponse ===== -/
section
set_option autoImplicit true


/-! The additive analytic comparison applied to an actual root separator.
The local coefficient may vanish at the real base; it is never a denominator. -/
namespace ZeroFreeness.Holant
open PottsCI PottsCI.FinDist HolantCoupling Set Metric
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
set_option linter.unusedSectionVars false

theorem norm_exponential_le_anchor (h a : ℂ) (ha : ‖h - a‖ ≤ (1 / 8 : ℝ)) :
    ‖Complex.exp h‖ ≤ (4 / 3 : ℝ) * ‖Complex.exp a‖ := by
  have hb := norm_exp_sub_one_le_third (h - a) (ha.trans (by norm_num))
  have ht := norm_sub_norm_le (Complex.exp (h - a)) (1 : ℂ)
  rw [norm_one] at ht
  have hh : ‖Complex.exp (h - a)‖ ≤ (4 / 3 : ℝ) := by linarith
  have heq : Complex.exp h = Complex.exp (h - a) * Complex.exp a := by
    rw [← Complex.exp_add, sub_add_cancel]
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E}

theorem localError_bound (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : P.State) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (z : E → ℂ)
    (h : P.State → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hD : ‖P.coefficientComplex he hs b ξ z - (P.coefficientReal he hs b ξ x : ℂ)‖ ≤ β)
    (hdom : (P.exteriorInstance ξ).toInstance.realPartition x ≤
      (P.child he hs b).toInstance.realPartition x)
    (hexp : Complex.exp (h ξ) = (P.exteriorInstance ξ).toInstance.complexPartition z /
      ((P.exteriorInstance ξ).toInstance.realPartition x : ℂ))
    (hosc : ‖h ξ - h P.emptyState‖ ≤ (1 / 8 : ℝ)) :
    ‖P.localError he hs b ξ x z‖ ≤ β * (4 / 3) * ‖Complex.exp (h P.emptyState)‖ := by
  let Q := (P.exteriorInstance ξ).toInstance.realPartition x
  let Z := (P.child he hs b).toInstance.realPartition x
  have hQ : 0 < Q := P.exterior_real_pos ξ x hx
  have hZ : 0 < Z := P.child_real_pos he hs b x hx
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have heq : (P.exteriorInstance ξ).toInstance.complexPartition z = Complex.exp (h ξ) * (Q : ℂ) :=
    (eq_div_iff hQc).mp hexp |>.symm
  have hh := norm_exponential_le_anchor (h ξ) (h P.emptyState) hosc
  unfold localError
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  have hr : Q / Z ≤ 1 := (div_le_one hZ).mpr hdom
  have hr0 : 0 ≤ Q / Z := (div_pos hQ hZ).le
  calc
    _ = ‖P.coefficientComplex he hs b ξ z - (P.coefficientReal he hs b ξ x : ℂ)‖ *
        (Q / Z) * ‖Complex.exp (h ξ)‖ := by ring
    _ ≤ β * 1 * ((4 / 3) * ‖Complex.exp (h P.emptyState)‖) :=
      mul_le_mul (mul_le_mul hD hr hr0 hβ) hh (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem totalError_bound (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (z : E → ℂ)
    (h : P.State → ℂ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hbudget : (Fintype.card P.State : ℝ) * β * (4 / 3) ≤ δ)
    (hD : ∀ ξ, ‖P.coefficientComplex he hs b ξ z - (P.coefficientReal he hs b ξ x : ℂ)‖ ≤ β)
    (hdom : ∀ ξ, (P.exteriorInstance ξ).toInstance.realPartition x ≤
      (P.child he hs b).toInstance.realPartition x)
    (hexp : ∀ ξ, Complex.exp (h ξ) = (P.exteriorInstance ξ).toInstance.complexPartition z /
      ((P.exteriorInstance ξ).toInstance.realPartition x : ℂ))
    (hosc : ∀ ξ, ‖h ξ - h P.emptyState‖ ≤ (1 / 8 : ℝ)) :
    ‖∑ ξ, P.localError he hs b ξ x z‖ ≤ δ * ‖Complex.exp (h P.emptyState)‖ := by
  calc
    _ ≤ ∑ ξ, ‖P.localError he hs b ξ x z‖ := norm_sum_le _ _
    _ ≤ ∑ _ξ : P.State, β * (4 / 3) * ‖Complex.exp (h P.emptyState)‖ :=
      Finset.sum_le_sum fun ξ _ => P.localError_bound he hs b ξ x hx z h hβ
        (hD ξ) (hdom ξ) (hexp ξ) (hosc ξ)
    _ = ((Fintype.card P.State : ℝ) * β * (4 / 3)) * ‖Complex.exp (h P.emptyState)‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (norm_nonneg _)

/-- The actual separator closes the continued edge response once smaller
instances supply the exterior logarithms and the real coupling selects a
shell. The errors are estimated from the actual finite coefficients. -/
theorem response_bound_of_exterior_logs (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) {R ε α β δ : ℝ} (p : ActivityPath H.edges R ε)
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 2 / 9)
    (hδbudget : δ ≤ α / 16)
    (hbudget : (Fintype.card P.State : ℝ) * β * (4 / 3) ≤ δ)
    (h : P.State → ℂ → ℂ)
    (hh : ∀ ξ, DifferentiableOn ℂ (h ξ) (ball 0 p.radius))
    (hh0 : ∀ ξ, h ξ 0 = 0)
    (hexp : ∀ t ∈ ball 0 p.radius, ∀ ξ, Complex.exp (h ξ t) =
      (P.exteriorInstance ξ).toInstance.complexPartition (p.activity t) /
        ((P.exteriorInstance ξ).toInstance.realPartition p.base : ℂ))
    (hlip : ∀ t ∈ ball 0 p.radius, ∀ ξ ζ,
      ‖h ξ t - h ζ t‖ ≤ α * subsetHam ξ.val ζ.val)
    (hosc : ∀ t ∈ ball 0 p.radius, ∀ ξ ζ, ‖h ξ t - h ζ t‖ ≤ (1 / 8 : ℝ))
    (hD : ∀ b t, t ∈ ball 0 p.radius → ∀ ξ,
      ‖P.coefficientComplex he hs b ξ (p.activity t) -
        (P.coefficientReal he hs b ξ p.base : ℂ)‖ ≤ β)
    (hdom : ∀ b ξ, (P.exteriorInstance ξ).toInstance.realPartition p.base ≤
      (P.child he hs b).toInstance.realPartition p.base)
    (hW : W (fun ξ ζ : P.State => subsetHam ξ.val ζ.val)
      (P.law he hs true p.base (fun a ha => (p.realBox a (Finset.mem_of_mem_erase ha)).1))
      (P.law he hs false p.base (fun a ha => (p.realBox a (Finset.mem_of_mem_erase ha)).1)) ≤ 1 / 64) :
    ResponseBound H e he hs p α := by
  let hx : ∀ a ∈ H.edges.erase e, 0 ≤ p.base a :=
    fun a ha => (p.realBox a (Finset.mem_of_mem_erase ha)).1
  let μ (b : Bool) := P.law he hs b p.base hx
  let Z (b : Bool) (t : ℂ) := (P.child he hs b).toInstance.complexPartition (p.activity t)
  let X (b : Bool) := (P.child he hs b).toInstance.realPartition p.base
  let err (b : Bool) (t : ℂ) := Z b t / (X b : ℂ) -
    exponentialAverage (μ b) (fun ξ => h ξ t)
  have hX (b : Bool) : 0 < X b := P.child_real_pos he hs b p.base hx
  have hXc (b : Bool) : (X b : ℂ) ≠ 0 := by exact_mod_cast (hX b).ne'
  have hsubset (b : Bool) : (P.child he hs b).edges ⊆ H.edges := by
    cases b <;> exact Finset.erase_subset e H.edges
  have hZdiff (b : Bool) : DifferentiableOn ℂ (Z b) (ball 0 p.radius) :=
    (p.restrict (hsubset b)).instance_differentiable (P.child he hs b).toInstance
  have hZ0 (b : Bool) : Z b 0 = (X b : ℂ) :=
    (p.restrict (hsubset b)).instance_at_zero (P.child he hs b).toInstance
  have herrdiff (b : Bool) : DifferentiableOn ℂ (err b) (ball 0 p.radius) :=
    (hZdiff b |>.div_const (X b : ℂ)).sub
      (exponentialAverage_differentiable (μ b) h (ball 0 p.radius) hh)
  have herr0 (b : Bool) : err b 0 = 0 := by
    simp [err, hZ0, hXc, exponentialAverage, hh0]
  have herrEq (b : Bool) (t : ℂ) (ht : t ∈ ball 0 p.radius) :
      err b t = ∑ ξ, P.localError he hs b ξ p.base (p.activity t) := by
    have heq := P.response_eq_average_add_error he hs b p.base hx (p.activity t)
    simp_rw [← hexp t ht] at heq
    change Z b t / (X b : ℂ) = exponentialAverage (μ b) (fun ξ => h ξ t) + _ at heq
    dsimp only [err]
    rw [heq, add_sub_cancel_left]
  have herrbound (b : Bool) (t : ℂ) (ht : t ∈ ball 0 p.radius) :
      ‖err b t‖ ≤ δ * ‖Complex.exp (h P.emptyState t)‖ := by
    rw [herrEq b t ht]
    exact P.totalError_bound he hs b p.base hx (p.activity t) (fun ξ => h ξ t) hβ hbudget
      (hD b t ht) (hdom b) (hexp t ht) (fun ξ => hosc t ht ξ P.emptyState)
  intro L hL hL0 hLexp t ht
  have hb := continued_additive_response (μ true) (μ false) h P.emptyState
    (err true) (err false) L (fun ξ ζ : P.State => subsetHam ξ.val ζ.val)
    p.radius_pos hα hδ hδsmall hδbudget hW hh (herrdiff true) (herrdiff false) hL
    hh0 (herr0 true) (herr0 false) hL0 hlip hosc (herrbound true) (herrbound false)
    (by
      intro u hu
      have heq (b : Bool) : exponentialAverage (μ b) (fun ξ => h ξ u) + err b u = Z b u / (X b : ℂ) := by
        dsimp [err]
        ring
      rw [heq true, heq false]
      exact hLexp u hu) t ht
  exact hb.le

end RootSeparator
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.SeparatorResponse


/-! ===== transplanted module ZeroFreeness.Holant.ShellMarginals ===== -/
section
set_option autoImplicit true


/-!
# The separator laws are actual Gibbs marginals

The shell masses in the analytic response formula are proved equal to the
pushforward of the actual finite-subset Gibbs laws.  Infeasible ambient states
have zero mass; the common typed shell space retains zero-activity states.
-/

namespace ZeroFreeness.Holant
open scoped BigOperators
open PottsCI PottsCI.FinDist ZeroFreeness.HolantCoupling
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E R : Type*} [Fintype V] [DecidableEq E]

theorem union_inter_shell (S J ξ B : Finset E) (hd : Disjoint S J)
    (hξ : ξ ⊆ S) (hB : B ⊆ J) : (ξ ∪ B) ∩ S = ξ := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hξ,
    Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_right hB).symm, Finset.union_empty]

/-- Exact reindexing of a prescribed shell fiber. -/
theorem sum_powerset_fiber [AddCommMonoid R] (S J ξ : Finset E) (hd : Disjoint S J)
    (hξ : ξ ⊆ S) (F : Finset E → R) :
    (∑ T ∈ (S ∪ J).powerset, if T ∩ S = ξ then F T else 0) =
      ∑ B ∈ J.powerset, F (ξ ∪ B) := by
  rw [sum_powerset_union S J hd, Finset.sum_eq_single ξ]
  · apply Finset.sum_congr rfl
    intro B hB
    rw [union_inter_shell S J ξ B hd hξ (Finset.mem_powerset.mp hB), if_pos rfl]
  · intro η hη hne
    apply Finset.sum_eq_zero
    intro B hB
    rw [union_inter_shell S J η B hd (Finset.mem_powerset.mp hη)
      (Finset.mem_powerset.mp hB), if_neg hne]
  · intro hnot
    exact (hnot (Finset.mem_powerset.mpr hξ)).elim

/-- Summing exactly one actual shell fiber gives its separator factor. -/
theorem partition_shell_fiber [Field R] (inc : E → V → Prop) (I S O ξ : Finset E)
    (f : V → ℕ → R) (z : E → R) (hSI : Disjoint S I) (hSO : Disjoint S O)
    (hIO : Disjoint I O) (hsep : EdgeSeparated inc I O) (hξ : ξ ⊆ S)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0) :
    (∑ T ∈ (S ∪ (I ∪ O)).powerset, if T ∩ S = ξ then weight inc f z T else 0) =
      separatorCoefficient inc I O ξ f z * partition inc O (exteriorSignature inc O ξ f) z := by
  rw [sum_powerset_fiber S (I ∪ O) ξ (Finset.disjoint_union_right.mpr ⟨hSI, hSO⟩) hξ,
    sum_powerset_union I O hIO]
  simp_rw [separatorCoefficient, partition, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := O.powerset)]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  exact separator_weight_factorization inc I O ξ A B f z hsep
    (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)
    (hSI.mono hξ (Finset.mem_powerset.mp hA))
    (hSO.mono hξ (Finset.mem_powerset.mp hB))
    (hIO.mono (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)) htail

section Gibbs
variable [Fintype E] [DecidableEq V]

/-- The ambient zero extension and the actual powerset sum have identical fibers. -/
theorem sum_restrictedWeight_indicator (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (p : Finset E → Prop) [DecidablePred p] :
    (∑ T : Finset E, if p T then restrictedWeight inc edges f x T else 0) =
      ∑ T ∈ edges.powerset, if p T then weight inc f x T else 0 := by
  have hi (T : Finset E) : (if p T then restrictedWeight inc edges f x T else 0) =
      if T ⊆ edges then (if p T then weight inc f x T else 0) else 0 := by
    unfold restrictedWeight
    split_ifs <;> rfl
  simp_rw [hi]
  rw [← Finset.sum_filter]
  congr 1
  ext T
  simp

/-- The pointwise actual Gibbs shell marginal is the normalized fiber sum. -/
theorem gibbs_shell_mass (inc : E → V → Prop) (edges S ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ edges, 0 ≤ x e) :
    (mapLaw (gibbs inc edges f x hf hf0 hx) (fun T => T ∩ S)).w ξ =
      (∑ T ∈ edges.powerset, if T ∩ S = ξ then weight inc f x T else 0) /
        partition inc edges f x := by
  simp only [mapLaw, FinDist.bind_w, FinDist.pure, gibbs_apply, mul_ite, mul_one, mul_zero]
  calc
    _ = (∑ T : Finset E, if T ∩ S = ξ then restrictedWeight inc edges f x T else 0) /
        partition inc edges f x := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : T ∩ S = ξ
      · simp [h]
      · simp [h, Ne.symm h]
    _ = _ := congrArg (fun t : ℝ => t / partition inc edges f x)
      (sum_restrictedWeight_indicator inc edges f x (fun T => T ∩ S = ξ))

theorem gibbs_shell_mass_of_subset (inc : E → V → Prop) (I S O ξ : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (hf : ∀ v k, 0 ≤ f v k)
    (hf0 : ∀ v, 0 < f v 0) (hx : ∀ e ∈ S ∪ (I ∪ O), 0 ≤ x e)
    (hSI : Disjoint S I) (hSO : Disjoint S O) (hIO : Disjoint I O)
    (hsep : EdgeSeparated inc I O) (hξ : ξ ⊆ S)
    (htail : ∀ v j k, f v j = 0 → f v (j + k) = 0) :
    (mapLaw (gibbs inc (S ∪ (I ∪ O)) f x hf hf0 hx) (fun T => T ∩ S)).w ξ =
      separatorCoefficient inc I O ξ f x * partition inc O (exteriorSignature inc O ξ f) x /
        partition inc (S ∪ (I ∪ O)) f x := by
  erw [gibbs_shell_mass, partition_shell_fiber inc I S O ξ f x hSI hSO hIO hsep hξ htail]

theorem exterior_partition_ofReal (inc : E → V → Prop) (O ξ : Finset E)
    (f : V → Signature) (x : E → ℝ) :
    partition inc O (exteriorSignature inc O ξ (complexValues f)) (fun e => (x e : ℂ)) =
      ((partition inc O (exteriorSignature inc O ξ (realValues f)) x : ℝ) : ℂ) := by
  simp [partition, weight, signatureWeight, exteriorSignature, complexValues, realValues,
    apply_ite Complex.ofReal]

namespace RootSeparator
variable {H : NormalizedInstance V E} {e : E}

theorem exterior_signature_common_real (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : Finset E) :
    exteriorSignature H.incidence P.exterior ξ (realValues (P.child he hs b).signature) =
      exteriorSignature H.incidence P.exterior ξ (realValues (H.zeroChild e).signature) := by
  cases b with
  | false => rfl
  | true =>
    funext v k
    unfold exteriorSignature
    split_ifs with hv
    · simp only [child, ↓reduceIte, realValues,
        H.oneChild_signature_eq_zeroChild_off_root e he hs v (P.root_exterior v hv)]
    · rfl

theorem exteriorInstance_realPartition (P : RootSeparator H e) (ξ : P.State) (x : E → ℝ) :
    (P.exteriorInstance ξ).toInstance.realPartition x =
      partition H.incidence P.exterior
        (exteriorSignature H.incidence P.exterior ξ.val (realValues (H.zeroChild e).signature)) x := by
  have h := (H.zeroChild e).exteriorInstance_complexPartition P.exterior ξ.val
    ((H.zeroChild e).exterior_bound P.exterior ξ.val P.exterior_subset
      ((P.state_subset ξ).trans P.shell_subset)
      (P.shell_exterior.mono_left (P.state_subset ξ))) (P.state_feasible ξ) (fun e => (x e : ℂ))
  change (P.exteriorInstance ξ).toInstance.complexPartition (fun e => (x e : ℂ)) = _ at h
  rw [Instance.complexPartition_ofReal, exterior_partition_ofReal] at h
  exact_mod_cast h

/-- Every common exterior is bounded by either real child, including common
states which are structurally impossible in the one-child. -/
theorem exterior_real_le_child (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (ξ : P.State) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    (P.exteriorInstance ξ).toInstance.realPartition x ≤
      (P.child he hs b).toInstance.realPartition x := by
  rw [P.exteriorInstance_realPartition,
    ← P.exterior_signature_common_real he hs b ξ.val]
  have hp := exterior_partition_le_parent H.incidence P.interior P.shell P.exterior ξ.val
    (realValues (P.child he hs b).signature) x P.shell_interior P.shell_exterior
    P.interior_exterior P.separated (signature_zero_tail _)
    (fun v k => ((P.child he hs b).signature v).nonneg k)
    (P.child he hs b).normalized (fun a ha => hx a (P.interior_subset ha))
    (fun a ha => hx a (P.shell_subset ha)) (fun a ha => hx a (P.exterior_subset ha))
    (signature_shift_le _ (P.child he hs b).normalized)
  simpa only [P.cover, Instance.realPartition, child_incidence, child_edges] using hp

/-- The actual Gibbs law on the fixed ambient powerset, for either child. -/
def gibbsLaw (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) : FinDist (Finset E) :=
  gibbs H.incidence (H.edges.erase e) (realValues (P.child he hs b).signature) x
    (fun v k => ((P.child he hs b).signature v).nonneg k)
    (fun v => ((P.child he hs b).signature v).zero_pos) hx

def ambientLaw (P : RootSeparator H e) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (b : Bool) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) : FinDist (Finset E) :=
  mapLaw (P.gibbsLaw he hs b x hx) (fun T => T ∩ P.shell)

/-- Each typed shell mass is exactly the actual Gibbs intersection marginal. -/
theorem ambientLaw_mass (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (ξ : P.State) :
    (P.ambientLaw he hs b x hx).w ξ.val = (P.law he hs b x hx).w ξ := by
  unfold ambientLaw gibbsLaw
  erw [gibbs_shell_mass, ← P.cover,
    partition_shell_fiber H.incidence P.interior P.shell P.exterior ξ.val _ x
      P.shell_interior P.shell_exterior P.interior_exterior P.separated
      (P.state_subset ξ) (signature_zero_tail _),
    P.exterior_signature_common_real he hs b ξ.val, ← P.exteriorInstance_realPartition ξ x]
  simp only [law, coefficientReal, Instance.realPartition, child_incidence, child_edges, P.cover]

theorem ambientLaw_zero_of_not_subset (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (ξ : Finset E) (hξ : ¬ ξ ⊆ P.shell) :
    (P.ambientLaw he hs b x hx).w ξ = 0 := by
  unfold ambientLaw gibbsLaw
  erw [gibbs_shell_mass]
  have hz : (∑ T ∈ (H.edges.erase e).powerset,
      if T ∩ P.shell = ξ then weight H.incidence (realValues (P.child he hs b).signature) x T else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro T _
    apply if_neg
    intro h
    exact hξ (h ▸ Finset.inter_subset_right)
  rw [hz, zero_div]

/-- The ambient shell law has zero mass outside the common feasible support. -/
theorem ambientLaw_zero_of_not_state (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (ξ : Finset E) (hξ : ξ ∉ P.states) :
    (P.ambientLaw he hs b x hx).w ξ = 0 := by
  by_cases hsub : ξ ⊆ P.shell
  · have hcommon : ¬ ShellSurvives H.incidence (complexValues (H.zeroChild e).signature) ξ := by
      intro hc
      exact hξ (((H.zeroChild e).mem_shellStates P.shell ξ).2
        ⟨hsub, (shell_survives_iff_feasible _ _ _).1 hc⟩)
    have hdead : ¬ ShellSurvives H.incidence (realValues (P.child he hs b).signature) ξ := by
      intro hr
      have hc : ShellSurvives H.incidence (complexValues (P.child he hs b).signature) ξ := by
        intro v
        exact Complex.ofReal_ne_zero.mpr (hr v)
      exact hcommon (P.survives_imp_common he hs b ξ hc)
    unfold ambientLaw gibbsLaw
    erw [gibbs_shell_mass, ← P.cover,
      partition_shell_fiber H.incidence P.interior P.shell P.exterior ξ _ x
        P.shell_interior P.shell_exterior P.interior_exterior P.separated hsub (signature_zero_tail _),
      separatorCoefficient_zero_of_not_survives _ _ _ _ _ _ (signature_zero_tail _) hdead,
      zero_mul, zero_div]
  · exact P.ambientLaw_zero_of_not_subset he hs b x hx ξ hsub

/-- Regard a feasible ambient shell as a typed state.  The fallback is used only
on states to which every child shell marginal assigns mass zero. -/
def liftShell (P : RootSeparator H e) (ξ : Finset E) : P.State :=
  if h : ξ ∈ P.states then ⟨ξ, h⟩ else P.emptyState

def shellProjection (P : RootSeparator H e) (T : Finset E) : P.State :=
  P.liftShell (T ∩ P.shell)

@[simp] theorem liftShell_state (P : RootSeparator H e) (ξ : P.State) :
    P.liftShell ξ.val = ξ := by simp [liftShell, ξ.property]

theorem lift_ambientLaw (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    mapLaw (P.ambientLaw he hs b x hx) P.liftShell = P.law he hs b x hx := by
  apply FinDist.ext
  funext ξ
  simp only [mapLaw, FinDist.bind_w, FinDist.pure]
  rw [Finset.sum_eq_single ξ.val]
  · simp [P.ambientLaw_mass he hs b x hx ξ]
  · intro η _ hne
    by_cases hη : η ∈ P.states
    · have hdiff : ξ ≠ P.liftShell η := by
        intro h
        have hh := congrArg Subtype.val h
        exact hne (by simpa only [liftShell, dif_pos hη] using hh.symm)
      rw [if_neg hdiff, mul_zero]
    · rw [P.ambientLaw_zero_of_not_state he hs b x hx η hη, zero_mul]
  · simp

/-- The analytic law is literally the pushforward of the actual Gibbs law
onto the common structurally feasible shell space. -/
theorem law_eq_projected_gibbs (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) :
    mapLaw (P.gibbsLaw he hs b x hx) P.shellProjection = P.law he hs b x hx := by
  rw [show P.shellProjection = (fun T => P.liftShell (T ∩ P.shell)) from rfl,
    ← ZeroFreeness.mapLaw_comp]
  exact P.lift_ambientLaw he hs b x hx

/-- On every configuration of nonzero Gibbs mass, the typed projection is
the literal intersection with the shell. -/
theorem shellProjection_val_of_ne_zero (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (b : Bool) (x : E → ℝ)
    (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a) (T : Finset E)
    (hT : (P.gibbsLaw he hs b x hx).w T ≠ 0) :
    (P.shellProjection T).val = T ∩ P.shell := by
  have hle : (P.gibbsLaw he hs b x hx).w T ≤
      (P.ambientLaw he hs b x hx).w (T ∩ P.shell) := by
    have h := Finset.single_le_sum
      (f := fun U => (P.gibbsLaw he hs b x hx).w U *
        (if T ∩ P.shell = U ∩ P.shell then (1 : ℝ) else 0))
      (fun U _ => mul_nonneg ((P.gibbsLaw he hs b x hx).nonneg U)
        (by split_ifs <;> norm_num)) (Finset.mem_univ T)
    simpa [ambientLaw, mapLaw, FinDist.bind_w, FinDist.pure] using h
  have hm : T ∩ P.shell ∈ P.states := by
    by_contra hm
    rw [P.ambientLaw_zero_of_not_state he hs b x hx _ hm] at hle
    exact hT (le_antisymm hle ((P.gibbsLaw he hs b x hx).nonneg T))
  simp [shellProjection, liftShell, hm]

/-- Project any actual root coupling onto the common typed shell support. -/
def projectedCoupling (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a)
    (π : Coupling (P.gibbsLaw he hs false x hx) (P.gibbsLaw he hs true x hx)) :
    Coupling (P.law he hs false x hx) (P.law he hs true x hx) where
  w := (mapCoupling π P.shellProjection P.shellProjection).w
  nonneg := (mapCoupling π P.shellProjection P.shellProjection).nonneg
  sum_row ξ := by
    rw [← P.law_eq_projected_gibbs he hs false x hx]
    exact (mapCoupling π P.shellProjection P.shellProjection).sum_row ξ
  sum_col ξ := by
    rw [← P.law_eq_projected_gibbs he hs true x hx]
    exact (mapCoupling π P.shellProjection P.shellProjection).sum_col ξ

/-- Typed projection has exactly the ordinary intersection cost.  The
arbitrary fallback on zero-mass ambient states contributes no transport cost. -/
theorem projectedCoupling_cost (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a)
    (π : Coupling (P.gibbsLaw he hs false x hx) (P.gibbsLaw he hs true x hx))
    (d : Finset E → Finset E → ℝ) :
    (P.projectedCoupling he hs x hx π).cost (fun ξ η => d ξ.val η.val) =
      π.cost (fun T U => d (T ∩ P.shell) (U ∩ P.shell)) := by
  change (mapCoupling π P.shellProjection P.shellProjection).cost _ = _
  rw [cost_mapCoupling]
  unfold Coupling.cost
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro U _
  dsimp only
  by_cases hπ : π.w T U = 0
  · rw [hπ, zero_mul, zero_mul]
  · have hT : (P.gibbsLaw he hs false x hx).w T ≠ 0 := fun h => hπ (π.eq_zero_of_row h U)
    have hU : (P.gibbsLaw he hs true x hx).w U ≠ 0 := fun h => hπ (π.eq_zero_of_col h T)
    rw [P.shellProjection_val_of_ne_zero he hs false x hx T hT,
      P.shellProjection_val_of_ne_zero he hs true x hx U hU]

/-- Transport on the typed feasible shell laws is bounded by the transport
cost of literal shell intersections on the original child configurations. -/
theorem W_law_le_intersection (P : RootSeparator H e) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) (x : E → ℝ) (hx : ∀ a ∈ H.edges.erase e, 0 ≤ x a)
    (d : Finset E → Finset E → ℝ) (hd : ∀ T U, 0 ≤ d T U) :
    W (fun ξ η : P.State => d ξ.val η.val)
        (P.law he hs false x hx) (P.law he hs true x hx) ≤
      W (fun T U => d (T ∩ P.shell) (U ∩ P.shell))
        (P.gibbsLaw he hs false x hx) (P.gibbsLaw he hs true x hx) := by
  apply le_W
  intro π
  have hbound := W_le_cost (d := fun ξ η : P.State => d ξ.val η.val)
    (fun ξ η => hd ξ.val η.val) (P.projectedCoupling he hs x hx π)
  exact hbound.trans_eq (P.projectedCoupling_cost he hs x hx π d)

end RootSeparator
end Gibbs
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.ShellMarginals


/-! ===== transplanted module ZeroFreeness.Holant.UniformResponse ===== -/
section
set_option autoImplicit true


/-! The actual, uniform response step. The real coupling selects an ambient
sphere, smaller residual instances give its exterior logarithms, and the
finite coefficient estimates close the complex response bound. -/
namespace ZeroFreeness.Holant
open Finset Set Metric PottsCI PottsCI.FinDist HolantCoupling
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_response_step (G : SimpleGraph V) (F : Finset Signature)
    (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) {R : ℝ} (hR : 0 ≤ R)
    (pars : TransferParameters (2 * (Δ - 1)) (residualGrowthBound F) R
      (2 * ((1 + (residualCouplingA F) ^ 2 * R) ^ Δ - 1)))
    (H : NormalizedInstance V (Sym2 V)) (hinc : H.incidence = graphIncidence)
    (hE : H.edges ⊆ G.edgeFinset) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (p : ActivityPath H.edges R pars.epsilon)
    (hsmallNZ : ∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
      K.edges ⊆ H.edges → K.edges.card < H.edges.card →
      (∀ v, K.signature v ∈ residualFamily F) →
      ∀ t ∈ ball (0 : ℂ) p.radius, K.toInstance.complexPartition (p.activity t) ≠ 0)
    (hsmallResponse : ∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
      ∀ hK : K.edges ⊆ H.edges, K.edges.card < H.edges.card →
      (∀ v, K.signature v ∈ residualFamily F) →
      ∀ a (ha : a ∈ K.edges) (hs : K.OneSurvives a),
      ResponseBound K a ha hs (p.restrict hK) pars.alpha)
    (e : Sym2 V) (he : e ∈ H.edges) (hs : H.OneSurvives e) :
    ResponseBound H e he hs p pars.alpha := by
  have hpair : TwoEndpoints H.incidence H.edges := by
    rw [hinc]
    exact (graph_twoEndpoints G).mono hE
  have hdegree : ∀ v, selectedDegree H.incidence H.edges v ≤ Δ := by
    intro v
    rw [hinc]
    exact (selectedDegree_mono graphIncidence hE v).trans
      (by simpa only [selectedDegree_graph] using hΔ v)
  let hx : ∀ a ∈ H.edges.erase e, 0 ≤ p.base a :=
    fun a ha => (p.realBox a (mem_of_mem_erase ha)).1
  let μ := signatureGibbs H.incidence (H.edges.erase e) (H.zeroChild e).signature p.base hx
  let ν := signatureGibbs H.incidence (H.edges.erase e) (H.oneChild e he hs).signature p.base hx
  have hCI : W subsetHam μ ν ≤ 2 * ((1 + (residualCouplingA F) ^ 2 * R) ^ Δ - 1) :=
    residual_family_sharp_child_W_le F H hF p.base R Δ hR p.realBox hpair hdegree e he hs
  obtain ⟨r, hr, hcost⟩ := exists_low_ambient_shell_cost H (ambientLineGraph G) e μ ν
    pars.layers_pos hCI
  let P := ambientSeparator H (ambientLineGraph G) e he
    (ambientLineGraph_compatible G H hinc hE) r
  have hlocal : (P.shell ∪ P.interior).card ≤ pars.localSize :=
    (ambient_local_card_le H (ambientLineGraph G) e r pars.layers (2 * (Δ - 1)) hr
      (ambientLineGraph_degree_le G Δ hΔ)).trans pars.ball_bound
  obtain ⟨h, hd, hzero, hexp, hlip, hosc⟩ := P.exists_inductive_exterior_logs he F hF
    pars.alpha_pos.le p hsmallNZ hsmallResponse
  obtain ⟨_, hD, hbudget, hshell⟩ := P.separator_estimates he hs F hF pars hR hlocal
    (fun a ha => hpair.card_eq_two a ha) p
  have hW : W (fun ξ η : P.State => subsetHam ξ.val η.val)
      (P.law he hs true p.base hx) (P.law he hs false p.base hx) ≤ 1 / 64 := by
    rw [HolantCoupling.W_comm _ _ (fun ξ η : P.State => subsetHam ξ.val η.val)
      (fun ξ η => subsetHam_nonneg ξ.val η.val) (fun ξ η => subsetHam_comm ξ.val η.val)]
    apply (P.W_law_le_intersection he hs p.base hx subsetHam subsetHam_nonneg).trans
    exact hcost.trans pars.coupling_small
  exact P.response_bound_of_exterior_logs he hs p pars.alpha_pos
    (pars.localErrorBound_nonneg (residualGrowthBound_nonneg F) hR)
    (pars.totalErrorBound_nonneg (residualGrowthBound_nonneg F) hR)
    pars.totalErrorBound_small pars.error_small hbudget h hd hzero
    (fun t ht ξ => hexp ξ t ht) hlip
    (fun t ht ξ η => (hosc t ht ξ η).trans hshell)
    (fun b t ht ξ => hD b ξ t ht)
    (fun b ξ => P.exterior_real_le_child he hs b ξ p.base hx) hW

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.UniformResponse


/-! ===== transplanted module ZeroFreeness.Holant.Parent ===== -/
section
set_option autoImplicit true


/-! The nonvanishing induction step for the actual Holant finite sum. -/
namespace ZeroFreeness.Holant
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V E : Type*} [Fintype V] [DecidableEq E]
set_option linter.unusedSectionVars false

theorem childCoefficient_nonneg (inc : E → V → Prop) (f : V → ℕ → ℝ)
    (e : E) (hf : ∀ v k, 0 ≤ f v k) : 0 ≤ childCoefficient inc f e := by
  exact Finset.prod_nonneg fun v _ => by
    split_ifs <;> first | exact hf v 1 | norm_num

@[simp] theorem childCoefficient_ofReal (inc : E → V → Prop) (f : V → ℕ → ℝ) (e : E) :
    childCoefficient inc (fun v k => (f v k : ℂ)) e = (childCoefficient (R := ℝ) inc f e : ℂ) := by
  simp [childCoefficient, Complex.ofReal_prod, apply_ite]

@[simp] theorem normalizedChildSignature_ofReal (inc : E → V → Prop)
    (f : V → ℕ → ℝ) (e : E) :
    normalizedChildSignature inc (fun v k => (f v k : ℂ)) e =
      fun v k => (normalizedChildSignature (R := ℝ) inc f e v k : ℂ) := by
  funext v k
  by_cases h : inc e v <;> simp [normalizedChildSignature, h]

theorem normalizedChildSignature_nonneg (inc : E → V → Prop)
    (f : V → ℕ → ℝ) (e : E) (hf : ∀ v k, 0 ≤ f v k) :
    ∀ v k, 0 ≤ normalizedChildSignature inc f e v k := by
  intro v k
  unfold normalizedChildSignature
  split_ifs
  · exact div_nonneg (hf v _) (hf v _)
  · exact hf v _

theorem normalizedChildSignature_zero (inc : E → V → Prop)
    (f : V → ℕ → ℝ) (e : E) (hf0 : ∀ v, f v 0 = 1)
    (hf1 : ∀ v, inc e v → 0 < f v 1) :
    ∀ v, normalizedChildSignature inc f e v 0 = 1 := by
  intro v
  by_cases h : inc e v
  · simp [normalizedChildSignature, h, (hf1 v h).ne']
  · simp [normalizedChildSignature, h, hf0 v]

/-- The real normalized child ratio is positive and at most one. This
remains valid when the activity of the edge being pinned is zero. -/
theorem child_ratio_mem (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (e : E)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, f v 0 = 1)
    (hf1 : ∀ v, inc e v → 0 < f v 1)
    (hx : ∀ a ∈ edges.erase e, 0 ≤ x a)
    (hshift : ∀ v k, inc e v → k ≤ selectedDegree inc (edges.erase e) v →
      f v (k + 1) / f v 1 ≤ f v k) :
    partition inc (edges.erase e) (normalizedChildSignature inc f e) x /
      partition inc (edges.erase e) f x ∈ Set.Ioc 0 1 := by
  have h0 := partition_pos inc (edges.erase e) f x hf (fun v => by rw [hf0]; norm_num) hx
  have h1 := partition_pos inc (edges.erase e) (normalizedChildSignature inc f e) x
    (normalizedChildSignature_nonneg inc f e hf)
    (fun v => by rw [normalizedChildSignature_zero inc f e hf0 hf1]; norm_num) hx
  exact ⟨div_pos h1 h0, (div_le_one h0).mpr (child_partition_le inc edges f x e hf hx hshift)⟩

theorem partition_ne_zero_of_child_response (inc : E → V → Prop) (edges : Finset E)
    (f : V → ℕ → ℝ) (x : E → ℝ) (z : E → ℂ) (e : E) (he : e ∈ edges)
    (hf : ∀ v k, 0 ≤ f v k) (hf0 : ∀ v, f v 0 = 1)
    (hf1 : ∀ v, inc e v → 0 < f v 1) (hx : ∀ a ∈ edges, 0 ≤ x a)
    (hshift : ∀ v k, inc e v → k ≤ selectedDegree inc (edges.erase e) v →
      f v (k + 1) / f v 1 ≤ f v k)
    (hZ0 : partition inc (edges.erase e) (fun v k => (f v k : ℂ)) z ≠ 0)
    (ℓ : ℂ) (hℓ : ‖ℓ‖ ≤ (1 / 4 : ℝ))
    (hexp : Complex.exp ℓ =
      (partition inc (edges.erase e) (fun v k => (normalizedChildSignature (R := ℝ) inc f e v k : ℂ)) z /
        (partition (R := ℝ) inc (edges.erase e) (normalizedChildSignature inc f e) x : ℂ)) /
      (partition inc (edges.erase e) (fun v k => (f v k : ℂ)) z /
        (partition (R := ℝ) inc (edges.erase e) f x : ℂ)))
    (hsmall : childCoefficient inc f e * ‖z e - (x e : ℂ)‖ * (4 / 3) < 1) :
    partition inc edges (fun v k => (f v k : ℂ)) z ≠ 0 := by
  let Z0 := partition inc (edges.erase e) (fun v k => (f v k : ℂ)) z
  let Z1 := partition inc (edges.erase e)
    (fun v k => (normalizedChildSignature (R := ℝ) inc f e v k : ℂ)) z
  let X0 := partition inc (edges.erase e) f x
  let X1 := partition inc (edges.erase e) (normalizedChildSignature inc f e) x
  have hx' : ∀ a ∈ edges.erase e, 0 ≤ x a := fun a ha => hx a (Finset.mem_of_mem_erase ha)
  have hX0 : 0 < X0 := partition_pos inc (edges.erase e) f x hf
    (fun v => by rw [hf0]; norm_num) hx'
  have hX1 : 0 < X1 := partition_pos inc (edges.erase e) (normalizedChildSignature inc f e) x
    (normalizedChildSignature_nonneg inc f e hf)
    (fun v => by rw [normalizedChildSignature_zero inc f e hf0 hf1]; norm_num) hx'
  have hX0c : (X0 : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hX1c : (X1 : ℂ) ≠ 0 := by exact_mod_cast hX1.ne'
  have hr := child_ratio_mem inc edges f x e hf hf0 hf1 hx' hshift
  have hfct := edge_factor_ne_zero (childCoefficient_nonneg inc f e hf) (hx e he)
    ⟨hr.1.le, hr.2⟩ (z e) ℓ hℓ hsmall
  have hEq : Z1 = Z0 * ((X1 / X0 : ℝ) : ℂ) * Complex.exp ℓ := by
    have hZ0' : Z0 ≠ 0 := hZ0
    change Complex.exp ℓ = (Z1 / (X1 : ℂ)) / (Z0 / (X0 : ℂ)) at hexp
    rw [Complex.ofReal_div, hexp]
    field_simp [hX0c, hX1c, hZ0']
  have h1c : ∀ v, inc e v → (f v 1 : ℂ) ≠ 0 := fun v hv => by exact_mod_cast (hf1 v hv).ne'
  rw [partition_normalized_deletion inc edges (fun v k => (f v k : ℂ)) z e he h1c,
    childCoefficient_ofReal, normalizedChildSignature_ofReal]
  change Z0 + z e * (childCoefficient (R := ℝ) inc f e : ℂ) * Z1 ≠ 0
  rw [hEq]
  have hid : Z0 + z e * (childCoefficient (R := ℝ) inc f e : ℂ) *
      (Z0 * ((X1 / X0 : ℝ) : ℂ) * Complex.exp ℓ) =
      Z0 * (1 + (childCoefficient (R := ℝ) inc f e : ℂ) * z e *
        ((X1 / X0 : ℝ) : ℂ) * Complex.exp ℓ) := by ring
  rw [hid]
  exact mul_ne_zero hZ0 hfct

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Parent


/-! ===== transplanted module ZeroFreeness.Holant.PathParent ===== -/
section
set_option autoImplicit true


/-!
# Parent nonvanishing on an activity path

The nonvanishing and response parts of strong induction meet here.  The
child response logarithm is constructed from actual nonzero analytic child
partitions; its size is then supplied by `ResponseBound`.  Empty instances
and structurally zero one-children are handled separately by their exact
partition identities.
-/

namespace ZeroFreeness.Holant

open scoped BigOperators
open Set Metric

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem childCoefficient_le_growthBound (F : Finset Signature) (H : NormalizedInstance V E)
    (hF : ∀ v, H.signature v ∈ residualFamily F) (e : E)
    (htwo : (Finset.univ.filter (H.incidence e)).card = 2) :
    childCoefficient H.incidence (realValues H.signature) e ≤ (residualGrowthBound F) ^ 2 := by
  have hle : childCoefficient H.incidence (realValues H.signature) e ≤
      ∏ v, if H.incidence e v then residualGrowthBound F else 1 := by
    apply Finset.prod_le_prod
    · intro v _
      by_cases hv : H.incidence e v
      · simpa [realValues, hv] using (H.signature v).nonneg 1
      · simp [hv]
    · intro v _
      by_cases hv : H.incidence e v
      · simpa [realValues, hv] using residual_first_le_growthBound F (hF v)
      · simp [hv]
  have hprod : (∏ v, if H.incidence e v then residualGrowthBound F else 1) =
      (residualGrowthBound F) ^ 2 := by
    rw [← Finset.prod_filter]
    simp [htwo]
  exact hle.trans_eq hprod

namespace NormalizedInstance

/-- Actual nonzero child paths have an analytic response logarithm
normalized at the real base, without a global principal-branch assumption. -/
theorem exists_response_log (H : NormalizedInstance V E) (e : E) (he : e ∈ H.edges)
    (hs : H.OneSurvives e) {R ε : ℝ} (p : ActivityPath H.edges R ε)
    (hzero : ∀ t ∈ ball 0 p.radius, (H.zeroChild e).toInstance.complexPartition (p.activity t) ≠ 0)
    (hone : ∀ t ∈ ball 0 p.radius, (H.oneChild e he hs).toInstance.complexPartition (p.activity t) ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 p.radius) ∧ L 0 = 0 ∧
      ∀ t ∈ ball 0 p.radius, Complex.exp (L t) =
        ((H.oneChild e he hs).toInstance.complexPartition (p.activity t) /
          ((H.oneChild e he hs).toInstance.realPartition p.base : ℂ)) /
        ((H.zeroChild e).toInstance.complexPartition (p.activity t) /
          ((H.zeroChild e).toInstance.realPartition p.base : ℂ)) := by
  let pc := p.restrict (Finset.erase_subset e H.edges)
  have hD0 := pc.instance_differentiable (H.zeroChild e).toInstance
  have hD1 := pc.instance_differentiable (H.oneChild e he hs).toInstance
  have hbase0 := pc.instance_at_zero (H.zeroChild e).toInstance
  have hbase1 := pc.instance_at_zero (H.oneChild e he hs).toInstance
  change (H.zeroChild e).toInstance.complexPartition (p.activity 0) =
    ((H.zeroChild e).toInstance.realPartition p.base : ℂ) at hbase0
  change (H.oneChild e he hs).toInstance.complexPartition (p.activity 0) =
    ((H.oneChild e he hs).toInstance.realPartition p.base : ℂ) at hbase1
  obtain ⟨L, hL, hL0, hLexp⟩ := exists_child_response_log
    (fun t => (H.oneChild e he hs).toInstance.complexPartition (p.activity t))
    (fun t => (H.zeroChild e).toInstance.complexPartition (p.activity t))
    p.radius_pos hD1 hD0 hone hzero
  refine ⟨L, hL, hL0, fun t ht => ?_⟩
  simpa only [hbase0, hbase1] using hLexp t ht

/-- The surviving-edge parent step, instantiated with actual residual
signatures and the response logarithm on the activity path. -/
theorem path_ne_zero_of_child_response (H : NormalizedInstance V E)
    (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (e : E) (he : e ∈ H.edges) (hs : H.OneSurvives e)
    (htwo : (Finset.univ.filter (H.incidence e)).card = 2)
    {R ε α : ℝ} (p : ActivityPath H.edges R ε) (hα : α ≤ 1 / 4)
    (hsmall : (residualGrowthBound F) ^ 2 * ε * (4 / 3) < 1)
    (hzero : ∀ t ∈ ball 0 p.radius, (H.zeroChild e).toInstance.complexPartition (p.activity t) ≠ 0)
    (hone : ∀ t ∈ ball 0 p.radius, (H.oneChild e he hs).toInstance.complexPartition (p.activity t) ≠ 0)
    (hresponse : ResponseBound H e he hs p α) :
    ∀ t ∈ ball 0 p.radius, H.toInstance.complexPartition (p.activity t) ≠ 0 := by
  obtain ⟨L, hL, hL0, hLexp⟩ := H.exists_response_log e he hs p hzero hone
  have hnorm := hresponse L hL hL0 hLexp
  have hcoef := childCoefficient_le_growthBound F H hF e htwo
  intro t ht
  have hsmall' : childCoefficient H.incidence (realValues H.signature) e *
      ‖p.activity t e - (p.base e : ℂ)‖ * (4 / 3) < 1 := by
    have hle := mul_le_mul hcoef (p.near t ht e he).le
      (norm_nonneg _) (sq_nonneg (residualGrowthBound F))
    exact (mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 4 / 3)).trans_lt hsmall
  apply partition_ne_zero_of_child_response H.incidence H.edges
    (realValues H.signature) p.base (p.activity t) e he
    (fun v k => (H.signature v).nonneg k) H.normalized hs
    (fun a ha => (p.realBox a ha).1)
  · intro v k hv _
    exact (H.signature v).first_shift_le (H.normalized v) (hs v hv) k
  · have h := hzero t ht
    rw [H.zeroChild_complexPartition] at h
    exact h
  · exact (hnorm t ht).trans hα
  · have h := hLexp t ht
    rw [H.oneChild_complexPartition, H.zeroChild_complexPartition,
      H.oneChild_realPartition, H.zeroChild_realPartition] at h
    have hcv : complexValues H.signature =
        fun v k => (realValues H.signature v k : ℂ) := rfl
    rw [hcv, normalizedChildSignature_ofReal] at h
    exact h
  · exact hsmall'

/-- Complete parent step for simultaneous nonvanishing/response induction.
The statement includes empty edge sets and structurally dead one-children. -/
theorem path_ne_zero_of_children (H : NormalizedInstance V E)
    (F : Finset Signature) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (htwo : ∀ e ∈ H.edges, (Finset.univ.filter (H.incidence e)).card = 2)
    {R ε α : ℝ} (p : ActivityPath H.edges R ε) (hα : α ≤ 1 / 4)
    (hsmall : (residualGrowthBound F) ^ 2 * ε * (4 / 3) < 1)
    (hzero : ∀ e, ∀ _he : e ∈ H.edges, ∀ t ∈ ball 0 p.radius,
      (H.zeroChild e).toInstance.complexPartition (p.activity t) ≠ 0)
    (hone : ∀ e, ∀ he : e ∈ H.edges, ∀ hs : H.OneSurvives e, ∀ t ∈ ball 0 p.radius,
      (H.oneChild e he hs).toInstance.complexPartition (p.activity t) ≠ 0)
    (hresponse : ∀ e, ∀ he : e ∈ H.edges, ∀ hs : H.OneSurvives e, ResponseBound H e he hs p α) :
    ∀ t ∈ ball 0 p.radius, H.toInstance.complexPartition (p.activity t) ≠ 0 := by
  by_cases hempty : H.edges = ∅
  · intro t _ht
    simp [Instance.complexPartition, hempty, complexValues, H.normalized]
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  by_cases hs : H.OneSurvives e
  · exact H.path_ne_zero_of_child_response F hF e he hs (htwo e he) p hα hsmall
      (hzero e he) (hone e he hs) (hresponse e he hs)
  · intro t ht
    rw [H.complexPartition_dead_edge e he hs]
    exact hzero e he t ht

end NormalizedInstance
end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.PathParent


/-! ===== transplanted module ZeroFreeness.Holant.StrongInduction ===== -/
section
set_option autoImplicit true


/-!
# Simultaneous strong induction on the number of free Holant edges

The response-step argument is isolated as a callback so that the separator
construction can be supplied independently. Strong induction then derives
both actual path nonvanishing and the continued response property. All
smaller-instance hypotheses passed to the callback are proved recursively;
the parent nonvanishing step uses actual normalized child instances and
handles empty instances and structurally dead one-children.
-/
namespace ZeroFreeness.Holant
open Metric
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A response step supplied with both genuine strong-induction hypotheses
closes the entire nonvanishing/response induction.  The only numerical inputs
needed here are the response cap and the parent perturbation budget. -/
theorem path_simultaneous_of_response_step (G : SimpleGraph V) (F : Finset Signature)
    {R ε α : ℝ} (hα : α ≤ 1 / 4)
    (hparent : (residualGrowthBound F) ^ 2 * ε * (4 / 3) < 1)
    (responseStep : ∀ H : NormalizedInstance V (Sym2 V),
      H.incidence = graphIncidence → H.edges ⊆ G.edgeFinset →
      (∀ v, H.signature v ∈ residualFamily F) →
      ∀ p : ActivityPath H.edges R ε,
      (∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
        K.edges ⊆ H.edges → K.edges.card < H.edges.card →
        (∀ v, K.signature v ∈ residualFamily F) →
        ∀ t ∈ ball (0 : ℂ) p.radius, K.toInstance.complexPartition (p.activity t) ≠ 0) →
      (∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
        ∀ hK : K.edges ⊆ H.edges, K.edges.card < H.edges.card →
        (∀ v, K.signature v ∈ residualFamily F) →
        ∀ a (ha : a ∈ K.edges) (hs : K.OneSurvives a),
          ResponseBound K a ha hs (p.restrict hK) α) →
      ∀ e (he : e ∈ H.edges) (hs : H.OneSurvives e), ResponseBound H e he hs p α) :
    ∀ H : NormalizedInstance V (Sym2 V), H.incidence = graphIncidence →
      H.edges ⊆ G.edgeFinset → (∀ v, H.signature v ∈ residualFamily F) →
      ∀ p : ActivityPath H.edges R ε,
        (∀ t ∈ ball (0 : ℂ) p.radius, H.toInstance.complexPartition (p.activity t) ≠ 0) ∧
        (∀ e (he : e ∈ H.edges) (hs : H.OneSurvives e), ResponseBound H e he hs p α) := by
  have main : ∀ n : ℕ, ∀ H : NormalizedInstance V (Sym2 V),
      H.incidence = graphIncidence → H.edges ⊆ G.edgeFinset →
      (∀ v, H.signature v ∈ residualFamily F) → H.edges.card = n →
      ∀ p : ActivityPath H.edges R ε,
        (∀ t ∈ ball (0 : ℂ) p.radius, H.toInstance.complexPartition (p.activity t) ≠ 0) ∧
        (∀ e (he : e ∈ H.edges) (hs : H.OneSurvives e), ResponseBound H e he hs p α) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hinc hE hF hcard p
      have hsmallNZ : ∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
          K.edges ⊆ H.edges → K.edges.card < H.edges.card →
          (∀ v, K.signature v ∈ residualFamily F) →
          ∀ t ∈ ball (0 : ℂ) p.radius, K.toInstance.complexPartition (p.activity t) ≠ 0 := by
        intro K hKinc hKH hKcard hKF
        have hK := ih K.edges.card (by omega) K (hKinc.trans hinc) (hKH.trans hE)
          hKF rfl (p.restrict hKH)
        exact hK.1
      have hsmallResponse : ∀ K : NormalizedInstance V (Sym2 V), K.incidence = H.incidence →
          ∀ hK : K.edges ⊆ H.edges, K.edges.card < H.edges.card →
          (∀ v, K.signature v ∈ residualFamily F) →
          ∀ a (ha : a ∈ K.edges) (hs : K.OneSurvives a),
            ResponseBound K a ha hs (p.restrict hK) α := by
        intro K hKinc hKH hKcard hKF
        have hK := ih K.edges.card (by omega) K (hKinc.trans hinc) (hKH.trans hE)
          hKF rfl (p.restrict hKH)
        exact hK.2
      have hresponse := responseStep H hinc hE hF p hsmallNZ hsmallResponse
      have htwo : ∀ e ∈ H.edges, (Finset.univ.filter (H.incidence e)).card = 2 := by
        intro e he
        rw [hinc]
        exact graph_edge_two_endpoints G e (hE he)
      have hzero : ∀ e, ∀ _he : e ∈ H.edges, ∀ t ∈ ball (0 : ℂ) p.radius,
          (H.zeroChild e).toInstance.complexPartition (p.activity t) ≠ 0 := by
        intro e he
        exact hsmallNZ (H.zeroChild e) rfl (Finset.erase_subset e H.edges)
          (H.zeroChild_card_lt e he) (H.zeroChild_family F hF e)
      have hone : ∀ e, ∀ he : e ∈ H.edges, ∀ hs : H.OneSurvives e,
          ∀ t ∈ ball (0 : ℂ) p.radius,
            (H.oneChild e he hs).toInstance.complexPartition (p.activity t) ≠ 0 := by
        intro e he hs
        exact hsmallNZ (H.oneChild e he hs) rfl (Finset.erase_subset e H.edges)
          (H.zeroChild_card_lt e he) (H.oneChild_family F hF e he hs)
      exact ⟨H.path_ne_zero_of_children F hF htwo p hα hparent hzero hone hresponse,
        hresponse⟩
  intro H hinc hE hF p
  exact main H.edges.card H hinc hE hF rfl p

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.StrongInduction


/-! ===== transplanted module ZeroFreeness.Analysis.LocalStability ===== -/
section
set_option autoImplicit true


/-!
# Uniform local stability and endpoint patching

The finite-family compactness argument below supplies the analytic uniformity
step in the local-model argument of `main.tex:945`. It does not assert that
all graph instances are a finite family: the combinatorial reduction to a
bounded family is proved separately (`Potts.Transfer.BoundedLocalFamily`).

The final theorem is the endpoint-patching step of `main.tex:1255`. Its two
nonvanishing inputs are explicit here; `bounded_degree_potts_transfer`
derives them from coupling independence.
-/

namespace ZeroFreeness

open Set Metric

noncomputable section

/-- A finite family of continuous functions, nonzero on a compact set, has a
common relative perturbation bound near every point of that set. The radius
is chosen before the index and the base point. -/
theorem finite_family_relative_stability {ι : Type*} [Finite ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, Continuous (f i))
    (K : Set ℂ) (hK : IsCompact K)
    (hnz : ∀ i, ∀ x ∈ K, f i x ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ i, ∀ x ∈ K, ∀ z : ℂ, dist z x < ε →
      ‖f i z / f i x - 1‖ < η := by
  let D : Set (ℂ × ℂ) := (fun x : ℂ => (x, x)) '' K
  let U : Set (ℂ × ℂ) := ⋂ i, {p | ‖f i p.2 - f i p.1‖ < η * ‖f i p.1‖}
  have hD : IsCompact D := hK.image (continuous_id.prodMk continuous_id)
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((hf i).comp continuous_snd |>.sub ((hf i).comp continuous_fst) |>.norm)
      (continuous_const.mul ((hf i).comp continuous_fst |>.norm))
  have hDU : D ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    apply mem_iInter.mpr
    intro i
    change ‖f i x - f i x‖ < η * ‖f i x‖
    simpa using mul_pos hη (norm_pos_iff.mpr (hnz i x hx))
  obtain ⟨ε, hε, hnear⟩ := hD.exists_thickening_subset_open hU hDU
  refine ⟨ε, hε, ?_⟩
  intro i x hx z hzx
  have hp : (x, z) ∈ thickening ε D := by
    apply mem_thickening_iff.mpr
    refine ⟨(x, x), ⟨x, hx, rfl⟩, ?_⟩
    simpa only [dist_prod_same_left] using hzx
  have hb : ‖f i z - f i x‖ < η * ‖f i x‖ :=
    mem_iInter.mp (hnear hp) i
  rw [div_sub_one (hnz i x hx), norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr (hnz i x hx))).mpr hb

/-- Nonvanishing for a finite family follows from relative stability with
budget one. This includes empty index sets and empty compact sets. -/
theorem finite_family_zero_free {ι : Type*} [Finite ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, Continuous (f i))
    (K : Set ℂ) (hK : IsCompact K)
    (hnz : ∀ i, ∀ x ∈ K, f i x ≠ 0) :
    ∃ ε > 0, ∀ i, ∀ z ∈ thickening ε K, f i z ≠ 0 := by
  obtain ⟨ε, hε, hrel⟩ := finite_family_relative_stability f hf K hK hnz
    (η := 1) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro i z hz heq
  obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hz
  have h := hrel i x hx z hzx
  simp [heq] at h

/-- The finite-polynomial form used for bounded local Potts systems. -/
theorem finite_polynomial_relative_stability {ι : Type*} [Finite ι]
    (p : ι → Polynomial ℂ) (K : Set ℂ) (hK : IsCompact K)
    (hnz : ∀ i, ∀ x ∈ K, (p i).eval x ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ i, ∀ x ∈ K, ∀ z : ℂ, dist z x < ε →
      ‖(p i).eval z / (p i).eval x - 1‖ < η :=
  finite_family_relative_stability (fun i z => (p i).eval z)
    (fun i => (p i).continuous) K hK hnz hη

/-- The embedded antiferromagnetic real interval. -/
def pottsInterval : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1

theorem pottsInterval_isCompact : IsCompact pottsInterval :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- Patch a uniform disk at zero with uniform positive-base neighborhoods.
The index type can be infinite, e.g. all bounded-degree graph/pinning
instances. No uniformity as the positive base approaches zero is assumed. -/
theorem patch_endpoint_and_positive {ι : Type*} (F : ι → ℂ → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ i, ∀ z : ℂ, ‖z‖ < ρ → F i z ≠ 0)
    (hpositive : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ ε > 0, ∀ i, ∀ x ∈ Icc δ 1, ∀ z : ℂ,
        dist z (x : ℂ) < ε → F i z ≠ 0) :
    ∃ ε > 0, ∀ i, ∀ z ∈ thickening ε pottsInterval, F i z ≠ 0 := by
  let δ : ℝ := min (1 / 2) (ρ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδρ : δ ≤ ρ / 4 := min_le_right _ _
  obtain ⟨εp, hεp, hp⟩ := hpositive δ hδ (by linarith)
  refine ⟨min εp δ, lt_min hεp hδ, ?_⟩
  intro i z hz
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp hz
  obtain ⟨x, hx, rfl⟩ := hw
  by_cases hxd : x ≤ δ
  · apply hzero i z
    have hdist : dist z (x : ℂ) < δ := lt_of_lt_of_le hzw (min_le_right _ _)
    have hnorm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    have htri : ‖z‖ ≤ dist z (x : ℂ) + ‖(x : ℂ)‖ := by
      simpa only [dist_zero_right] using dist_triangle z (x : ℂ) 0
    rw [hnorm] at htri
    linarith
  · exact hp i x ⟨le_of_not_ge hxd, hx.2⟩ z
      (lt_of_lt_of_le hzw (min_le_left _ _))

end
end ZeroFreeness


end -- module ZeroFreeness.Analysis.LocalStability


/-! ===== transplanted module ZeroFreeness.Holant.LocalStability ===== -/
section
set_option autoImplicit true


/-! Multivariate compactness and the product domains in the Holant theorem.
The radius in `finite_family_relative_stability` is uniform over a finite
family and a compact real box, including its zero-activity faces. -/

namespace ZeroFreeness.Holant
open Set Metric
noncomputable section

/-- The diagonal-neighborhood compactness argument in any metric domain. -/
theorem finite_family_relative_stability {ι X : Type*} [Finite ι] [MetricSpace X]
    (f : ι → X → ℂ) (hf : ∀ i, Continuous (f i))
    (K : Set X) (hK : IsCompact K)
    (hnz : ∀ i, ∀ x ∈ K, f i x ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ i, ∀ x ∈ K, ∀ z, dist z x < ε →
      ‖f i z / f i x - 1‖ < η := by
  let D : Set (X × X) := (fun x : X => (x, x)) '' K
  let U : Set (X × X) := ⋂ i, {p | ‖f i p.2 - f i p.1‖ < η * ‖f i p.1‖}
  have hD : IsCompact D := hK.image (continuous_id.prodMk continuous_id)
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt ((hf i).comp continuous_snd |>.sub ((hf i).comp continuous_fst) |>.norm)
      (continuous_const.mul ((hf i).comp continuous_fst |>.norm))
  have hDU : D ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    apply mem_iInter.mpr
    intro i
    change ‖f i x - f i x‖ < η * ‖f i x‖
    simpa using mul_pos hη (norm_pos_iff.mpr (hnz i x hx))
  obtain ⟨ε, hε, hnear⟩ := hD.exists_thickening_subset_open hU hDU
  refine ⟨ε, hε, ?_⟩
  intro i x hx z hzx
  have hp : (x, z) ∈ thickening ε D := by
    apply mem_thickening_iff.mpr
    exact ⟨(x, x), ⟨x, hx, rfl⟩, by simpa only [dist_prod_same_left] using hzx⟩
  have hb : ‖f i z - f i x‖ < η * ‖f i x‖ := mem_iInter.mp (hnear hp) i
  rw [div_sub_one (hnz i x hx), norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr (hnz i x hx))).mpr hb

def realInterval (a b : ℝ) : Set ℂ := Complex.ofReal '' Icc a b

def realBox (E : Type*) (a b : ℝ) : Set (E → ℂ) :=
  Set.pi Set.univ (fun _ => realInterval a b)

/-- Cartesian power is taken before any union over the common upper bound. -/
def polytube (E : Type*) (ε a b : ℝ) : Set (E → ℂ) :=
  Set.pi Set.univ (fun _ => thickening ε (realInterval a b))

theorem realInterval_isCompact (a b : ℝ) : IsCompact (realInterval a b) :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem realBox_isCompact (E : Type*) (a b : ℝ) : IsCompact (realBox E a b) := by
  exact isCompact_univ_pi fun _ => realInterval_isCompact a b

theorem polytube_isOpen (E : Type*) [Finite E] (ε a b : ℝ) :
    IsOpen (polytube E ε a b) := by
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_thickening

theorem mem_polytube_iff {E : Type*} (z : E → ℂ) (ε a b : ℝ) :
    z ∈ polytube E ε a b ↔
      ∃ x : E → ℝ, (∀ e, x e ∈ Icc a b) ∧ (∀ e, ‖z e - (x e : ℂ)‖ < ε) := by
  constructor
  · intro hz
    have hx : ∀ e, ∃ x : ℝ, x ∈ Icc a b ∧ ‖z e - (x : ℂ)‖ < ε := by
      intro e
      obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := mem_thickening_iff.mp (hz e (mem_univ e))
      exact ⟨x, hx, by simpa [dist_eq_norm] using hw⟩
    choose x hx hzx using hx
    exact ⟨x, hx, hzx⟩
  · rintro ⟨x, hx, hzx⟩ e _
    apply mem_thickening_iff.mpr
    exact ⟨(x e : ℂ), ⟨x e, hx e, rfl⟩, by simpa [dist_eq_norm] using hzx e⟩

theorem finite_family_box_stability {ι E : Type*} [Finite ι] [Fintype E]
    (f : ι → (E → ℂ) → ℂ) (hf : ∀ i, Continuous (f i)) (a b : ℝ)
    (hnz : ∀ i, ∀ x : E → ℝ, (∀ e, x e ∈ Icc a b) → f i (fun e => (x e : ℂ)) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ i, ∀ x : E → ℝ, (∀ e, x e ∈ Icc a b) →
      ∀ z : E → ℂ, (∀ e, ‖z e - (x e : ℂ)‖ < ε) →
        ‖f i z / f i (fun e => (x e : ℂ)) - 1‖ < η := by
  have hnz' : ∀ i, ∀ x ∈ realBox E a b, f i x ≠ 0 := by
    intro i x hx
    have hs : ∀ e, ∃ t : ℝ, t ∈ Icc a b ∧ (t : ℂ) = x e := fun e => hx e (mem_univ e)
    choose t ht heq using hs
    have hfun : (fun e => (t e : ℂ)) = x := funext heq
    rw [← hfun]
    exact hnz i t ht
  obtain ⟨ε, hε, hrel⟩ := finite_family_relative_stability f hf (realBox E a b)
    (realBox_isCompact E a b) hnz' hη
  refine ⟨ε, hε, ?_⟩
  intro i x hx z hzx
  apply hrel i (fun e => (x e : ℂ)) (fun e _ => ⟨x e, hx e, rfl⟩) z
  exact (dist_pi_lt_iff hε).mpr (fun e => by simpa [dist_eq_norm] using hzx e)

theorem finite_family_box_zero_free {ι E : Type*} [Finite ι] [Fintype E]
    (f : ι → (E → ℂ) → ℂ) (hf : ∀ i, Continuous (f i)) (a b : ℝ)
    (hnz : ∀ i, ∀ x : E → ℝ, (∀ e, x e ∈ Icc a b) → f i (fun e => (x e : ℂ)) ≠ 0) :
    ∃ ε > 0, ∀ i, ∀ z ∈ polytube E ε a b, f i z ≠ 0 := by
  obtain ⟨ε, hε, hrel⟩ := finite_family_box_stability f hf a b hnz (η := 1) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro i z hz heq
  obtain ⟨x, hx, hzx⟩ := (mem_polytube_iff z ε a b).mp hz
  have h := hrel i x hx z hzx
  simp [heq] at h

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.LocalStability


/-! ===== transplanted module ZeroFreeness.Holant.Polytube ===== -/
section
set_option autoImplicit true


/-! The topology and reciprocal change of variables used at the end of
the Holant argument. All neighborhood widths are chosen before dimension. -/
namespace ZeroFreeness.Holant
open Set Metric
noncomputable section

def orthantNeighborhood (E : Type*) (width : ℝ → ℝ) : Set (E → ℂ) :=
  ⋃ R > 0, polytube E (width R) 0 R

theorem orthantNeighborhood_isOpen (E : Type*) [Finite E] (width : ℝ → ℝ) :
    IsOpen (orthantNeighborhood E width) :=
  isOpen_iUnion fun R => isOpen_iUnion fun _ => polytube_isOpen E (width R) 0 R

/-- Finiteness chooses one common real upper bound before taking the product. -/
theorem nonnegative_mem_orthantNeighborhood {E : Type*} [Fintype E]
    (width : ℝ → ℝ) (hwidth : ∀ R > 0, 0 < width R)
    (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (fun e => (x e : ℂ)) ∈ orthantNeighborhood E width := by
  let R := 1 + ∑ e, x e
  have hR : 0 < R := by
    have hs : 0 ≤ ∑ e, x e := Finset.sum_nonneg (fun e _ => hx e)
    dsimp [R]
    linarith
  refine mem_iUnion₂.mpr ⟨R, hR, ?_⟩
  apply (mem_polytube_iff _ _ _ _).mpr
  refine ⟨x, ?_, ?_⟩
  · intro e
    refine ⟨hx e, ?_⟩
    have he := Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ e)
    dsimp [R]
    linarith
  · intro e
    simpa using hwidth R hR

def diagonalNeighborhood (width : ℝ → ℝ) : Set ℂ :=
  ⋃ R > 0, thickening (width R) (realInterval 0 R)

theorem diagonalNeighborhood_isOpen (width : ℝ → ℝ) :
    IsOpen (diagonalNeighborhood width) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_thickening

theorem diagonal_mem_orthantNeighborhood {E : Type*} (width : ℝ → ℝ)
    {z : ℂ} (hz : z ∈ diagonalNeighborhood width) :
    (fun _ : E => z) ∈ orthantNeighborhood E width := by
  obtain ⟨R, hR, hzR⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨R, hR, fun _ _ => hzR⟩

theorem nonnegative_mem_diagonalNeighborhood (width : ℝ → ℝ)
    (hwidth : ∀ R > 0, 0 < width R) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ∈ diagonalNeighborhood width := by
  have hR : 0 < x + 1 := by linarith
  apply mem_iUnion₂.mpr ⟨x + 1, hR, ?_⟩
  exact mem_thickening_iff.mpr ⟨(x : ℂ), ⟨x, ⟨hx, by linarith⟩, rfl⟩,
    by simpa using hwidth (x + 1) hR⟩

/-- Uniform scalar inversion estimate, with the lower endpoint kept away
from zero. This bound has no dependence on the number of coordinates. -/
theorem inversion_bound {a x ε : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hε : ε ≤ a / 2) (z : ℂ) (hz : ‖z - (x : ℂ)‖ < ε) :
    z ≠ 0 ∧ ‖z⁻¹ - ((x⁻¹ : ℝ) : ℂ)‖ < 2 * ε / a ^ 2 := by
  have hx : 0 < x := ha.trans_le hax
  have hxnorm : ‖(x : ℂ)‖ = x := by simp [abs_of_pos hx]
  have ht := norm_sub_norm_le (x : ℂ) z
  rw [hxnorm, norm_sub_rev] at ht
  have hzlower : a / 2 < ‖z‖ := by linarith
  have hzn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hxn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨hzn, ?_⟩
  rw [Complex.ofReal_inv, inv_sub_inv hzn hxn, norm_div, norm_mul, norm_sub_rev, hxnorm]
  have hden : a ^ 2 / 2 ≤ ‖z‖ * x := by nlinarith
  have hdenpos : 0 < ‖z‖ * x := mul_pos (norm_pos_iff.mpr hzn) hx
  apply (div_lt_iff₀ hdenpos).mpr
  have hεpos : 0 < ε := (norm_nonneg _).trans_lt hz
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 2 * ε / a ^ 2 from div_nonneg (by positivity) ha2.le)
  have hid : (2 * ε / a ^ 2) * (a ^ 2 / 2) = ε := by field_simp
  rw [hid] at hmul
  exact hz.trans_le hmul

/-- A sufficient common width for passing from a positive cover box to
the matching box in reciprocal coordinates. -/
theorem reciprocal_polytube {E : Type*} {a b δ ε : ℝ}
    (ha : 0 < a) (hεa : ε ≤ a / 2) (hεδ : 2 * ε / a ^ 2 ≤ δ)
    (z : E → ℂ) (hz : z ∈ polytube E ε a b) :
    (∀ e, z e ≠ 0) ∧ (fun e => (z e)⁻¹) ∈ polytube E δ 0 a⁻¹ := by
  obtain ⟨x, hx, hzx⟩ := (mem_polytube_iff _ _ _ _).mp hz
  have hi := fun e => inversion_bound ha (hx e).1 hεa (z e) (hzx e)
  refine ⟨fun e => (hi e).1, ?_⟩
  apply (mem_polytube_iff _ _ _ _).mpr
  refine ⟨fun e => (x e)⁻¹, ?_, fun e => (hi e).2.trans_le hεδ⟩
  intro e
  have hxe : 0 < x e := ha.trans_le (hx e).1
  exact ⟨inv_nonneg.mpr hxe.le, inv_anti₀ ha (hx e).1⟩

theorem exists_reciprocal_width {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ a / 2 ∧ 2 * ε / a ^ 2 ≤ δ := by
  refine ⟨min (a / 2) (δ * a ^ 2 / 2), lt_min (by positivity) (by positivity),
    min_le_left _ _, ?_⟩
  have hmin := min_le_right (a / 2) (δ * a ^ 2 / 2)
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  linarith

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Polytube


/-! ===== transplanted module ZeroFreeness.Holant.TubeTheorem ===== -/
section
set_option autoImplicit true


/-! Lifting the residual-instance path theorem to the original graph
polynomial and its coordinatewise complex neighborhoods.  The width is
an input chosen before the graph, and the orthant union uses a common
real upper bound for every coordinate. -/
namespace ZeroFreeness.Holant
open Set Metric
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Activities outside the selected edge set never enter the partition. -/
theorem partition_congr_activities {E K : Type*} [DecidableEq E] [CommSemiring K]
    (inc : E → V → Prop) (edges : Finset E) (f : V → ℕ → K)
    (x z : E → K) (hxz : ∀ e ∈ edges, x e = z e) :
    partition inc edges f x = partition inc edges f z := by
  apply Finset.sum_congr rfl
  intro S hS
  unfold weight
  congr 1
  exact Finset.prod_congr rfl (fun e he => hxz e ((Finset.mem_powerset.mp hS) he))

/-- The already-proved path property, restricted to residual instances
inside one finite ambient simple graph. -/
def GraphFamilyPathNonzero (F : Finset Signature) (Δ : ℕ) (R ε : ℝ) : Prop :=
  ∀ G : SimpleGraph V, (∀ v, G.degree v ≤ Δ) →
    ∀ H : NormalizedInstance V (Sym2 V), H.incidence = graphIncidence →
      H.edges ⊆ G.edgeFinset → (∀ v, H.signature v ∈ residualFamily F) →
      ∀ p : ActivityPath H.edges R ε, ∀ t ∈ ball (0 : ℂ) p.radius,
        H.toInstance.complexPartition (p.activity t) ≠ 0

/-- Original, unnormalized graph signatures inherit the uniform path
theorem. Only the actual edges must lie in the coordinatewise tube. -/
theorem graphPartition_ne_zero_of_paths (F : Finset Signature) (Δ : ℕ)
    {R ε : ℝ} (hε : 0 < ε) (hpath : GraphFamilyPathNonzero (V := V) F Δ R ε)
    (G : SimpleGraph V) (hΔ : ∀ v, G.degree v ≤ Δ)
    (f : V → Signature) (hF : ∀ v, f v ∈ F)
    (harity : ∀ v, (f v).arity = G.degree v)
    (x : Sym2 V → ℝ) (z : Sym2 V → ℂ)
    (hx : ∀ e ∈ G.edgeFinset, x e ∈ Icc 0 R)
    (hz : ∀ e ∈ G.edgeFinset, ‖z e - (x e : ℂ)‖ < ε) :
    graphPartition G (complexValues f) z ≠ 0 := by
  let H := Instance.ofGraph G f harity
  obtain ⟨p, hr, hp⟩ := exists_activity_path_to H.normalize.edges hε x z hx hz
  have ht : (1 : ℂ) ∈ ball (0 : ℂ) p.radius := by
    simpa [mem_ball, dist_eq_norm] using hr
  have hNZ := hpath G hΔ H.normalize rfl (Finset.Subset.refl _)
    (H.normalize_family F hF) p 1 ht
  have heq : H.normalize.toInstance.complexPartition (p.activity 1) =
      H.normalize.toInstance.complexPartition z :=
    partition_congr_activities _ _ _ _ _ hp
  rw [heq] at hNZ
  change H.complexPartition z ≠ 0
  rw [H.complexPartition_normalize]
  apply mul_ne_zero _ hNZ
  exact Finset.prod_ne_zero_iff.mpr (fun v _ => by
    exact_mod_cast (H.signature v).zero_pos.ne')

/-- Product-neighborhood formulation with independent complex activities. -/
theorem graphPartition_polytube_ne_zero_of_paths (F : Finset Signature) (Δ : ℕ)
    {R ε : ℝ} (hε : 0 < ε) (hpath : GraphFamilyPathNonzero (V := V) F Δ R ε)
    (G : SimpleGraph V) (hΔ : ∀ v, G.degree v ≤ Δ)
    (f : V → Signature) (hF : ∀ v, f v ∈ F)
    (harity : ∀ v, (f v).arity = G.degree v)
    (z : Sym2 V → ℂ) (hz : z ∈ polytube (Sym2 V) ε 0 R) :
    graphPartition G (complexValues f) z ≠ 0 := by
  obtain ⟨x, hx, hzx⟩ := (mem_polytube_iff z ε 0 R).mp hz
  exact graphPartition_ne_zero_of_paths F Δ hε hpath G hΔ f hF harity x z
    (fun e _ => hx e) (fun e _ => hzx e)

/-- A single width function gives an open neighborhood of the nonnegative
orthant in every finite dimension; union is taken after the Cartesian product. -/
theorem graphPartition_orthant_ne_zero_of_paths (F : Finset Signature) (Δ : ℕ)
    (width : ℝ → ℝ) (hwidth : ∀ R > 0, 0 < width R)
    (hpath : ∀ R > 0, GraphFamilyPathNonzero (V := V) F Δ R (width R))
    (G : SimpleGraph V) (hΔ : ∀ v, G.degree v ≤ Δ)
    (f : V → Signature) (hF : ∀ v, f v ∈ F)
    (harity : ∀ v, (f v).arity = G.degree v)
    (z : Sym2 V → ℂ) (hz : z ∈ orthantNeighborhood (Sym2 V) width) :
    graphPartition G (complexValues f) z ≠ 0 := by
  obtain ⟨R, hR, hzR⟩ := mem_iUnion₂.mp hz
  exact graphPartition_polytube_ne_zero_of_paths F Δ (hwidth R hR) (hpath R hR)
    G hΔ f hF harity z hzR

/-- The same graph-independent scalar neighborhood works for all diagonal
specializations of the graph family. -/
theorem graphPartition_diagonal_ne_zero_of_paths (F : Finset Signature) (Δ : ℕ)
    (width : ℝ → ℝ) (hwidth : ∀ R > 0, 0 < width R)
    (hpath : ∀ R > 0, GraphFamilyPathNonzero (V := V) F Δ R (width R))
    (G : SimpleGraph V) (hΔ : ∀ v, G.degree v ≤ Δ)
    (f : V → Signature) (hF : ∀ v, f v ∈ F)
    (harity : ∀ v, (f v).arity = G.degree v)
    (z : ℂ) (hz : z ∈ diagonalNeighborhood width) :
    graphPartition G (complexValues f) (fun _ => z) ≠ 0 :=
  graphPartition_orthant_ne_zero_of_paths F Δ width hwidth hpath G hΔ f hF harity
    (fun _ => z) (diagonal_mem_orthantNeighborhood width hz)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.TubeTheorem


/-! ===== transplanted module ZeroFreeness.Holant.Theorem ===== -/
section
set_option autoImplicit true


/-! Uniform zero-freeness for the actual log-concave Boolean Holant model.
The parameters are chosen before the graph and the activity path. Every
smaller-instance input is discharged by simultaneous strong induction. -/
namespace ZeroFreeness.Holant
open Metric Set
universe u
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No coupling, logarithm, separator, or smaller-instance hypothesis remains
in this theorem. The same numerical budgets apply to all finite graphs. -/
theorem uniform_path_nonzero_and_response (F : Finset Signature) (Δ : ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (pars : TransferParameters (2 * (Δ - 1)) (residualGrowthBound F) R
      (2 * ((1 + (HolantCoupling.residualCouplingA F) ^ 2 * R) ^ Δ - 1)))
    (G : SimpleGraph V) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : NormalizedInstance V (Sym2 V)) (hinc : H.incidence = graphIncidence)
    (hE : H.edges ⊆ G.edgeFinset) (hF : ∀ v, H.signature v ∈ residualFamily F)
    (p : ActivityPath H.edges R pars.epsilon) :
    (∀ t ∈ ball (0 : ℂ) p.radius, H.toInstance.complexPartition (p.activity t) ≠ 0) ∧
    (∀ e (he : e ∈ H.edges) (hs : H.OneSurvives e), ResponseBound H e he hs p pars.alpha) :=
  path_simultaneous_of_response_step G F pars.alpha_small pars.parent_small
    (uniform_response_step G F Δ hΔ hR pars) H hinc hE hF p

/-- The manuscript's Holant polytube theorem. The radius is chosen before
the vertex type, graph, signature assignment, real anchors and independent
complex activities. Only genuine graph-edge coordinates are constrained.
The proof also covers degree bounds zero and one and a degenerate box. -/
theorem exists_uniform_holant_polytube (F : Finset Signature) (Δ : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ v, G.degree v ≤ Δ) →
      ∀ f : V → Signature, (∀ v, f v ∈ F) →
      (∀ v, (f v).arity = G.degree v) → ∀ z : Sym2 V → ℂ,
      (∀ e ∈ G.edgeFinset, ∃ x : ℝ, x ∈ Icc 0 R ∧ ‖z e - (x : ℂ)‖ < ε) →
      graphPartition G (complexValues f) z ≠ 0 := by
  obtain ⟨pars⟩ := exists_transferParameters (C :=
    2 * ((1 + (HolantCoupling.residualCouplingA F) ^ 2 * R) ^ Δ - 1))
    (2 * (Δ - 1)) (residualGrowthBound_nonneg F) hR
  refine ⟨pars.epsilon, pars.epsilon_pos, ?_⟩
  intro V _ _ G hΔ f hF harity z hz
  have hpath : GraphFamilyPathNonzero (V := V) F Δ R pars.epsilon := by
    intro G hΔ H hinc hE hF p
    exact (uniform_path_nonzero_and_response F Δ hR pars G hΔ H hinc hE hF p).1
  let x : Sym2 V → ℝ := fun e =>
    if he : e ∈ G.edgeFinset then Classical.choose (hz e he) else 0
  have hx (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      x e ∈ Icc 0 R ∧ ‖z e - (x e : ℂ)‖ < pars.epsilon := by
    simpa only [x, dif_pos he] using Classical.choose_spec (hz e he)
  exact graphPartition_ne_zero_of_paths F Δ pars.epsilon_pos hpath G hΔ f hF harity x z
    (fun e he => (hx e he).1) (fun e he => (hx e he).2)

end
end ZeroFreeness.Holant


end -- module ZeroFreeness.Holant.Theorem

/-! ===== Bridge to the platform definitions ===== -/

open Classical

namespace PottsCIZeroFree.Supplement

open PottsCIZeroFree

noncomputable section

/-- The values of a platform signature are nonnegative. -/
theorem t56_eval_nonneg (f : SymSig) (k : ℕ) : 0 ≤ f.eval k := by
  unfold SymSig.eval
  split_ifs
  · exact f.nonneg _
  · exact le_rfl

/-- Past the arity a platform signature vanishes. -/
theorem t56_eval_outside (f : SymSig) (k : ℕ) (hk : f.arity < k) : f.eval k = 0 := by
  unfold SymSig.eval
  rw [dif_neg (by omega)]

theorem t56_le_arity_of_pos (f : SymSig) {k : ℕ} (hk : 0 < f.eval k) : k ≤ f.arity := by
  by_contra h
  rw [t56_eval_outside f k (by omega)] at hk
  exact lt_irrefl _ hk

/-- A fixed fallback signature (the constant `1` of arity `0`), only used off the family. -/
def t56_trivialSig : ZeroFreeness.Holant.Signature where
  arity := 0
  value := fun k => if k = 0 then 1 else 0
  nonneg := by
    intro k
    split_ifs <;> norm_num
  outside := by
    intro k hk
    simp [show k ≠ 0 by omega]
  zero_pos := by simp
  support_interval := by
    intro i j k hij hjk hi hk
    have hk0 : k = 0 := by
      by_contra h
      simp [h] at hk
    have hj0 : j = 0 := by omega
    simp [hj0]
  log_concave := by
    intro k hk
    omega

/-- A log-concave platform signature with `f(0) > 0` is a signature of the formalization. -/
def t56_ofSymSig (f : SymSig) (hLC : f.LogConcave) (h0 : 0 < f.eval 0) :
    ZeroFreeness.Holant.Signature where
  arity := f.arity
  value := f.eval
  nonneg := t56_eval_nonneg f
  outside := t56_eval_outside f
  zero_pos := h0
  support_interval := by
    intro i j k hij hjk hi hk
    exact hLC.1 i j k hij hjk (t56_le_arity_of_pos f hk) hi hk
  log_concave := by
    intro k hk
    have h := hLC.2 (k + 1) (by omega) (by omega)
    simpa using h

/-- The total conversion: the formalization signature of `f` when `f` satisfies the hypotheses
of Theorem 5.6, and a fixed fallback otherwise. -/
def t56_toSig (f : SymSig) : ZeroFreeness.Holant.Signature :=
  if h : f.LogConcave ∧ 0 < f.eval 0 then t56_ofSymSig f h.1 h.2 else t56_trivialSig

theorem t56_toSig_arity (f : SymSig) (h : f.LogConcave ∧ 0 < f.eval 0) :
    (t56_toSig f).arity = f.arity := by
  rw [t56_toSig, dif_pos h]
  rfl

theorem t56_toSig_value (f : SymSig) (h : f.LogConcave ∧ 0 < f.eval 0) (k : ℕ) :
    (t56_toSig f).value k = f.eval k := by
  rw [t56_toSig, dif_pos h]
  rfl

/-- The degree of the formalization equals `(G.neighborSet v).ncard`, for any instances. -/
theorem t56_ncard_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) {v : V}
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

/-- The extension of an edge-indexed activity vector by zero off the edge set. -/
def t56_ext {V : Type} (G : SimpleGraph V) (z : G.edgeSet → ℂ) : Sym2 V → ℂ :=
  fun e => if h : e ∈ G.edgeSet then z ⟨e, h⟩ else 0

/-- Membership in a filter, for an arbitrary decidability instance. -/
theorem t56_mem_filter_any {α : Type} {p : α → Prop} (inst : DecidablePred p) (s : Finset α)
    (a : α) : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

/-- Membership in an image, for an arbitrary decidable-equality instance. -/
theorem t56_mem_image_any {α β : Type} (inst : DecidableEq β) (f : α → β) (s : Finset α)
    (b : β) : b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

/-- `deg_S(v)` of the platform is the formalization's selected degree of the image of `S`. -/
theorem t56_degIn_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset G.edgeSet) (v : V) :
    degIn S v = ZeroFreeness.Holant.selectedDegree ZeroFreeness.Holant.graphIncidence
      (S.map (Function.Embedding.subtype _)) v := by
  unfold degIn ZeroFreeness.Holant.selectedDegree ZeroFreeness.Holant.graphIncidence
  congr 1
  ext e
  rw [t56_mem_filter_any, t56_mem_filter_any, bind_pure_comp, Finset.fmap_def,
    t56_mem_image_any, Finset.mem_map]
  exact Iff.rfl

/-- The platform Holant polynomial is the formalization's graph partition function. -/
theorem t56_holantPoly_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f : V → SymSig) (g : V → ZeroFreeness.Holant.Signature)
    (hg : ∀ v k, (g v).value k = (f v).eval k) (z : G.edgeSet → ℂ) :
    holantPoly G f z =
      ZeroFreeness.Holant.graphPartition G (ZeroFreeness.Holant.complexValues g) (t56_ext G z) := by
  unfold holantPoly ZeroFreeness.Holant.graphPartition ZeroFreeness.Holant.partition
    ZeroFreeness.Holant.weight ZeroFreeness.Holant.signatureWeight
  refine Finset.sum_bij' (fun S _ => S.map (Function.Embedding.subtype _))
    (fun T _ => T.subtype (· ∈ G.edgeSet)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro e he
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp he
    exact SimpleGraph.mem_edgeFinset.mpr e'.2
  · intro T _
    exact Finset.mem_univ _
  · intro S _
    ext e
    simp
  · intro T hT
    ext e
    rw [Finset.mem_powerset] at hT
    constructor
    · intro he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_subtype.mp he'
    · intro he
      exact Finset.mem_map.mpr ⟨⟨e, SimpleGraph.mem_edgeFinset.mp (hT he)⟩,
        Finset.mem_subtype.mpr he, rfl⟩
  · intro S _
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      simp only [ZeroFreeness.Holant.complexValues, hg]
      congr 2
      exact t56_degIn_eq G S v
    · rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro e _
      simp [t56_ext]

/-- The width function: for `R ≥ 0` the uniform width of the formalization's polytube
theorem for the converted family, chosen before any graph. -/
def t56_eps (F : Finset ZeroFreeness.Holant.Signature) (Δ : ℕ) (R : ℝ) : ℝ :=
  if h : 0 ≤ R then
    Classical.choose (ZeroFreeness.Holant.exists_uniform_holant_polytube.{0} F Δ h)
  else 1

theorem t56_eps_pos (F : Finset ZeroFreeness.Holant.Signature) (Δ : ℕ) (R : ℝ) :
    0 < t56_eps F Δ R := by
  unfold t56_eps
  split_ifs with h
  · exact (Classical.choose_spec
      (ZeroFreeness.Holant.exists_uniform_holant_polytube.{0} F Δ h)).1
  · exact one_pos

theorem t56_eps_eq (F : Finset ZeroFreeness.Holant.Signature) (Δ : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    t56_eps F Δ R =
      Classical.choose (ZeroFreeness.Holant.exists_uniform_holant_polytube.{0} F Δ hR) := by
  unfold t56_eps
  rw [dif_pos hR]

/-- The polytube `U_ε([0,R])^E` is open. -/
theorem t56_tube_isOpen {E : Type} [Finite E] (ε R : ℝ) :
    IsOpen {z : E → ℂ | ∀ e, z e ∈ nbhd ε (Set.Icc 0 R)} := by
  have : {z : E → ℂ | ∀ e, z e ∈ nbhd ε (Set.Icc 0 R)} =
      ⋂ e, (fun z : E → ℂ => z e) ⁻¹' nbhd ε (Set.Icc 0 R) := by
    ext z
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun e =>
    (Metric.isOpen_thickening).preimage (continuous_apply e)

/-- Real points of `[0,R]` lie in `U_ε([0,R])` for `ε > 0`. -/
theorem t56_mem_nbhd {ε R x : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc 0 R) :
    (x : ℂ) ∈ nbhd ε (Set.Icc 0 R) :=
  Metric.self_subset_thickening hε _ ⟨x, hx, rfl⟩

/-- The main bridge: Theorem 5.6 in the platform's formulation. -/
theorem t56_main (Δ : ℕ) (ℱ : Finset SymSig) (hLC : ∀ f ∈ ℱ, f.LogConcave)
    (h0 : ∀ f ∈ ℱ, 0 < f.eval 0) :
    ∃ ε : ℝ → ℝ, (∀ R : ℝ, 0 < R → 0 < ε R) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), MaxDegLE G Δ →
        ∀ f : V → SymSig, (∀ v, f v ∈ ℱ ∧ (f v).arity = (G.neighborSet v).ncard) →
          (∀ R : ℝ, 0 < R → ∀ z : G.edgeSet → ℂ,
              (∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)) → holantPoly G f z ≠ 0) ∧
          IsOpen (⋃ R ∈ Set.Ioi (0 : ℝ),
              {z : G.edgeSet → ℂ | ∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)}) ∧
          (∀ x : G.edgeSet → ℝ, (∀ e, 0 ≤ x e) →
              (fun e => (x e : ℂ)) ∈ ⋃ R ∈ Set.Ioi (0 : ℝ),
                {z : G.edgeSet → ℂ | ∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)}) ∧
          (∀ w ∈ ⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R),
              holantPoly G f (fun _ => w) ≠ 0)) ∧
      IsOpen (⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R)) ∧
      (∀ x : ℝ, 0 ≤ x → (x : ℂ) ∈ ⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R)) := by
  set F : Finset ZeroFreeness.Holant.Signature := ℱ.image t56_toSig with hFdef
  refine ⟨t56_eps F Δ, fun R _ => t56_eps_pos F Δ R, ?_, ?_, ?_⟩
  · intro V _ G hG f hf
    -- the nonvanishing on every polytube, from the formalization's theorem
    have hnz : ∀ R : ℝ, 0 < R → ∀ z : G.edgeSet → ℂ,
        (∀ e, z e ∈ nbhd (t56_eps F Δ R) (Set.Icc 0 R)) → holantPoly G f z ≠ 0 := by
      intro R hR z hz
      have hsig : ∀ v, (f v).LogConcave ∧ 0 < (f v).eval 0 :=
        fun v => ⟨hLC _ (hf v).1, h0 _ (hf v).1⟩
      have hspec := (Classical.choose_spec
        (ZeroFreeness.Holant.exists_uniform_holant_polytube.{0} F Δ hR.le)).2
      rw [← t56_eps_eq F Δ hR.le] at hspec
      -- the hypotheses are proved against the formalization's own statement (its instances)
      have hne := hspec V G
        (fun v => by
          rw [← t56_ncard_eq_degree]
          exact hG v)
        (fun v => t56_toSig (f v))
        (fun v => Finset.mem_image.mpr ⟨f v, (hf v).1, rfl⟩)
        (fun v => by
          rw [t56_toSig_arity (f v) (hsig v), (hf v).2, t56_ncard_eq_degree])
        (t56_ext G z)
        (fun e he => by
          have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          obtain ⟨y, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_thickening_iff.mp (hz ⟨e, he'⟩)
          refine ⟨x, hx, ?_⟩
          rw [← dist_eq_norm]
          simpa [t56_ext, he'] using hd)
      rw [t56_holantPoly_eq G f (fun v => t56_toSig (f v))
        (fun v k => t56_toSig_value (f v) (hsig v) k) z]
      convert hne
    refine ⟨hnz, ?_, ?_, ?_⟩
    · exact isOpen_iUnion fun R => isOpen_iUnion fun _ => t56_tube_isOpen _ R
    · intro x hx
      have hs : 0 ≤ ∑ e, x e := Finset.sum_nonneg (fun e _ => hx e)
      refine Set.mem_iUnion₂.mpr ⟨1 + ∑ e, x e, by simp only [Set.mem_Ioi]; linarith, ?_⟩
      intro e
      refine t56_mem_nbhd (t56_eps_pos F Δ _) ⟨hx e, ?_⟩
      have := Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ e)
      linarith
    · intro w hw
      obtain ⟨R, hR, hwR⟩ := Set.mem_iUnion₂.mp hw
      exact hnz R hR (fun _ => w) (fun _ => hwR)
  · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_thickening
  · intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x + 1, by simp only [Set.mem_Ioi]; linarith, ?_⟩
    exact t56_mem_nbhd (t56_eps_pos F Δ _) ⟨hx, by linarith⟩

end

end PottsCIZeroFree.Supplement

open PottsCIZeroFree PottsCIZeroFree.Supplement in
theorem solution (Δ : ℕ) (hΔ : 2 ≤ Δ) (ℱ : Finset SymSig) (hLC : ∀ f ∈ ℱ, f.LogConcave)
    (h0 : ∀ f ∈ ℱ, 0 < f.eval 0) :
    ∃ ε : ℝ → ℝ, (∀ R : ℝ, 0 < R → 0 < ε R) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), MaxDegLE G Δ →
        ∀ f : V → SymSig, (∀ v, f v ∈ ℱ ∧ (f v).arity = (G.neighborSet v).ncard) →
          (∀ R : ℝ, 0 < R → ∀ z : G.edgeSet → ℂ,
              (∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)) → holantPoly G f z ≠ 0) ∧
          IsOpen (⋃ R ∈ Set.Ioi (0 : ℝ),
              {z : G.edgeSet → ℂ | ∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)}) ∧
          (∀ x : G.edgeSet → ℝ, (∀ e, 0 ≤ x e) →
              (fun e => (x e : ℂ)) ∈ ⋃ R ∈ Set.Ioi (0 : ℝ),
                {z : G.edgeSet → ℂ | ∀ e, z e ∈ nbhd (ε R) (Set.Icc 0 R)}) ∧
          (∀ w ∈ ⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R),
              holantPoly G f (fun _ => w) ≠ 0)) ∧
      IsOpen (⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R)) ∧
      (∀ x : ℝ, 0 ≤ x → (x : ℂ) ∈ ⋃ R ∈ Set.Ioi (0 : ℝ), nbhd (ε R) (Set.Icc 0 R)) :=
  PottsCIZeroFree.Supplement.t56_main Δ ℱ hLC h0
