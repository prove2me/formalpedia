-- Prove2me | solution 1 for SqueezeSense.theorem_39
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T22:10:57.975389+00:00
-- url     : https://prove2.me/submissions/c32ee3ad-e13e-4804-979e-9ca1f85dba49
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified
import Definitions.hex_28.hex_97.Def_SqueezeSense_Meas
import Theorems.hex_9f.hex_79.Thm_SqueezeSense_lemma_22
import Theorems.hex_d0.hex_4f.Thm_SqueezeSense_lemma_24_meas
import Theorems.hex_b4.hex_d4.Thm_SqueezeSense_lemma_38

open MeasureTheory ProbabilityTheory Filter Topology

namespace SqueezeSense


lemma UTree.Valid.mono {S S' tEnd : ℝ} (hSS : S ≤ S') :
    ∀ (U : UTree) (t : ℝ), U.Valid S tEnd t → U.Valid S' tEnd t := by
  intro U
  induction U with
  | leaf => intro t h; simpa [UTree.Valid] using h
  | coin next ih =>
      intro t h y
      exact ih y t (h y)
  | exp d a b next ih =>
      intro t h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y (t + d) (h5 y)⟩

lemma TTree.Valid.mono {S S' : ℝ} (hSS : S ≤ S') :
    ∀ (B : TTree) (tEnd t : ℕ), B.Valid S tEnd t → B.Valid S' tEnd t := by
  intro B
  induction B with
  | leaf => intro tEnd t h; simpa [TTree.Valid] using h
  | coin next ih =>
      intro tEnd t h y
      exact ih y tEnd t (h y)
  | cond2 τ a b next ih =>
      intro tEnd t h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y tEnd (t + τ) (h5 y)⟩
  | unit U next ih =>
      intro tEnd t h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, UTree.Valid.mono hSS U _ h2, fun ys => ih ys tEnd (t + 1) (h3 ys)⟩

lemma FTree.Valid.mono {T : ℕ} {α : Type} {S S' : ℝ} (hSS : S ≤ S') :
    ∀ (F : FTree T α) (n k : ℕ), F.Valid S n k → F.Valid S' n k := by
  intro F
  induction F with
  | stop a => intro n k h; simpa [FTree.Valid] using h
  | coin next ih =>
      intro n k h y
      exact ih y n k (h y)
  | cond3 τ a b next ih =>
      intro n k h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨h1, h2, h3, h4.elim (fun hh => Or.inl (le_trans hh hSS)) Or.inr,
        fun y => ih y n (k + τ) (h5 y)⟩
  | block B next ih =>
      intro n k h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1, TTree.Valid.mono hSS B _ _ h2, fun l => ih l n (k + 1) (h3 l)⟩

/-- `S'` is at most `⌈S'/T⌉₊ * T`: the sensing time fits in the number of blocks used. -/
lemma le_ceil_mul {T : ℕ} (hT : 1 ≤ T) (S' : ℝ) :
    S' ≤ ((⌈S' / T⌉₊ * T : ℕ) : ℝ) := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have h1 : S' / T ≤ (⌈S' / T⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : S' / T * T ≤ (⌈S' / T⌉₊ : ℝ) * T :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hTpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hTpos)] at h2
  calc S' ≤ (⌈S' / T⌉₊ : ℝ) * T := h2
    _ = ((⌈S' / T⌉₊ * T : ℕ) : ℝ) := by push_cast; ring

/-- Ceiling arithmetic: equal ceilings and a positive number of blocks give `T (n - 1) ≤ S`. -/
lemma ceil_arith {T : ℕ} (hT : 1 ≤ T) {S S' : ℝ} (h : ⌈S' / T⌉ = ⌈S / T⌉)
    (hn : ⌈S' / T⌉₊ ≠ 0) :
    (T : ℝ) * ((⌈S' / T⌉₊ : ℝ) - 1) ≤ S := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hSceil : ⌈S / T⌉₊ = ⌈S' / T⌉₊ := by
    rw [← Int.ceil_toNat, ← Int.ceil_toNat, h]
  have h1 : ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) < S / T :=
    ((Nat.ceil_eq_iff hn).mp hSceil).1
  have h2 : ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) * T < S := by
    have := mul_lt_mul_of_pos_right h1 hTpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hTpos)] at this
  have h3 : (1:ℕ) ≤ ⌈S' / T⌉₊ := Nat.one_le_iff_ne_zero.mpr hn
  have h4 : ((⌈S' / T⌉₊ : ℝ) - 1) = ((⌈S' / T⌉₊ - 1 : ℕ) : ℝ) := by
    push_cast [h3]
    ring
  rw [h4]
  linarith [h2]





/-! ### Bookkeeping around `fInt` -/

lemma iterInt_congr {X : Type} (I : (X → ENNReal) → ENNReal) (n : ℕ) {f g : List X → ENNReal}
    (h : ∀ l, f l = g l) : iterInt I n f = iterInt I n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
      simp only [iterInt]
      congr 1
      funext x
      exact ih (fun l => h (x :: l))

lemma intList_congr {X : Type} (I : (X → ENNReal) → ENNReal) {f g : List X → ENNReal}
    (h : ∀ l, f l = g l) : intList I f = intList I g := by
  simp only [intList]
  exact tsum_congr fun n => iterInt_congr I n h

lemma fInt_congr {f g : List FOut → ENNReal} (h : ∀ l, f l = g l) : fInt f = fInt g :=
  intList_congr _ h

/-- Reading a reward given by the indicator of a set through a Boolean good-set. -/
lemma FTree.ansVal_indicator {T : ℕ} {α : Type} (F : FTree T α) (good : Set α) (goodb : α → Bool)
    (hgood : ∀ a, goodb a = true ↔ a ∈ good) (l : List FOut) :
    F.ansVal (good.indicator 1) l = F.ansInd goodb l := by
  unfold FTree.ansVal FTree.ansInd
  cases h : F.ans l with
  | none => simp
  | some a =>
      by_cases hb : goodb a = true
      · have hmem : a ∈ good := (hgood a).mp hb
        simp [hb, Set.indicator_of_mem hmem]
      · have hmem : a ∉ good := fun hc => hb ((hgood a).mpr hc)
        simp [hb, Set.indicator_of_notMem hmem]

/-! ### The transfer, modulo the exchange of the coefficient integral with `fInt` -/

/-- **Transfer step with the analytic input named.**  If `F` simulates `G` in the sense of
`lemma_24` (`hG`) and the coefficient integral exchanges with `fInt` (`hswap`), then the success
probability of `G` against the block law `blockSignal T q` and the answer set `good` equals the
`FTree` success probability with the corresponding Boolean good-set. -/
theorem succProb_eq_success_of_swap {T : ℕ} {α : Type} (z : ℝ) (q : ProbabilityMeasure (Fin T → ℝ))
    (F : FTree T α) (G : GTree α)
    (hG : ∀ (m : ℕ → ℝ) (g : α → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : α → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l) ∂(blockSignal T q)) *
          F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T q))
    (good : Set α) (goodb : α → Bool) (hgood : ∀ a, goodb a = true ↔ a ∈ good) :
    success G stepSig (blockSignal T q) good = F.succProb (vz z) q goodb := by
  rw [success]
  have hcongr : (∫⁻ m, G.acc (stepSig m) (good.indicator 1) 0 ∂(blockSignal T q)) =
      ∫⁻ m, fInt (fun l =>
        ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal (good.indicator 1) l)
        ∂(blockSignal T q) :=
    lintegral_congr fun m => (hG m (good.indicator 1)).symm
  rw [hcongr, ← hswap (good.indicator 1), FTree.succProb]
  refine fInt_congr fun l => ?_
  simp only [FTree.leafLaw]
  rw [FTree.ansVal_indicator F good goodb hgood l]

/-! ### The two problem instances -/

/-- Learning Parity (`Solves14`): the singleton good set. -/
theorem success_parity_singleton {T : ℕ} (z : ℝ) (s : Fin T → Bool) (F : FTree T (Fin T → Bool))
    (G : GTree (Fin T → Bool))
    (hG : ∀ (m : ℕ → ℝ) (g : (Fin T → Bool) → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : (Fin T → Bool) → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (parityLaw T s))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (parityLaw T s))) :
    success G stepSig (blockSignal T (parityLaw T s)) {s} =
      F.succProb (vz z) (parityLaw T s) (fun a => decide (a = s)) := by
  refine succProb_eq_success_of_swap z (parityLaw T s) F G hG hswap {s}
    (fun a => decide (a = s)) ?_
  intro a
  simp

/-- Hypothesis Testing (`Solves19`), the `p` branch: good set `{false}`. -/
theorem success_ht_false {T : ℕ} (z : ℝ) (p : PMF (Fin T → Bool)) (F : FTree T Bool)
    (G : GTree Bool)
    (hG : ∀ (m : ℕ → ℝ) (g : Bool → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : Bool → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (htLaw p))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (htLaw p))) :
    success G stepSig (blockSignal T (htLaw p)) {false} =
      F.succProb (vz z) (htLaw p) (fun a => !a) := by
  refine succProb_eq_success_of_swap z (htLaw p) F G hG hswap {false} (fun a => !a) ?_
  intro a
  cases a <;> simp

/-- Hypothesis Testing (`Solves19`), the `q` branch: good set `{true}`. -/
theorem success_ht_true {T : ℕ} (z : ℝ) (q : PMF (Fin T → Bool)) (F : FTree T Bool)
    (G : GTree Bool)
    (hG : ∀ (m : ℕ → ℝ) (g : Bool → ENNReal),
      fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
        G.acc (stepSig m) g 0)
    (hswap : ∀ (g : Bool → ENNReal),
      fInt (fun l => (∫⁻ m, ENNReal.ofReal (F.dens (vz z) m 0 l)
          ∂(blockSignal T (htLaw q))) * F.ansVal g l) =
        ∫⁻ m, fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l)
          ∂(blockSignal T (htLaw q))) :
    success G stepSig (blockSignal T (htLaw q)) {true} =
      F.succProb (vz z) (htLaw q) (fun a => a) := by
  refine succProb_eq_success_of_swap z (htLaw q) F G hG hswap {true} (fun a => a) ?_
  intro a
  cases a <;> simp





namespace GTree

variable {α β : Type}

/-- Relabel the answers of a Gaussian protocol tree. -/
def map (f : α → β) : GTree α → GTree β
  | .stop a => .stop (f a)
  | .coin next => .coin fun y => (next y).map f
  | .exp e next => .exp e fun y => (next y).map f

@[simp] theorem map_stop (f : α → β) (a : α) : (GTree.stop a).map f = GTree.stop (f a) := rfl
@[simp] theorem map_coin (f : α → β) (next : E2 → GTree α) :
    (GTree.coin next).map f = GTree.coin fun y => (next y).map f := rfl
@[simp] theorem map_exp (f : α → β) (e : GaussExp) (next : E2 → GTree α) :
    (GTree.exp e next).map f = GTree.exp e fun y => (next y).map f := rfl

/-- The expected reward of the relabelled tree is that of the original tree with the reward
composed with the relabelling. -/
theorem acc_map (f : α → β) (G : GTree α) (s : ℝ → ℝ) (g : β → ENNReal) (t : ℝ) :
    (G.map f).acc s g t = G.acc s (fun a => g (f a)) t := by
  induction G generalizing t with
  | stop a => rfl
  | coin next ih => exact lintegral_congr fun y => ih y t
  | exp e next ih => exact lintegral_congr fun y => ih y (t + e.dur)

/-- Validity transports along a relabelling of the answers. -/
theorem Valid_map (f : α → β) (z S : ℝ) (G : GTree α) (t : ℝ) (h : G.Valid z S t) :
    (G.map f).Valid z S t := by
  induction G generalizing t with
  | stop a => trivial
  | coin next ih => exact fun y => ih y t (h y)
  | exp e next ih => exact ⟨h.1, h.2.1, fun y => ih _ _ (h.2.2 y)⟩

/-- Measurability transports along a relabelling of the answers. -/
theorem Meas_map (f : α → β) (G : GTree α) : G.Meas → (G.map f).Meas := by
  induction G with
  | stop a => intro _; exact .stop (f a)
  | coin next ih =>
      intro h
      cases h with
      | coin _ hsub hmeas =>
          exact .coin _ (fun y => ih y (hsub y)) (fun s g t => by
            simpa only [acc_map] using hmeas s (fun a => g (f a)) t)
  | exp e next ih =>
      intro h
      cases h with
      | exp e next hsub hmeas =>
          exact .exp _ _ (fun y => ih y (hsub y)) (fun s g t => by
            simpa only [acc_map] using hmeas s (fun a => g (f a)) t)

/-- The expected reward is monotone in the reward function. -/
theorem acc_mono {g g' : α → ENNReal} (h : ∀ a, g a ≤ g' a) (G : GTree α) (s : ℝ → ℝ) (t : ℝ) :
    G.acc s g t ≤ G.acc s g' t := by
  induction G generalizing t with
  | stop a => exact h a
  | coin next ih => exact lintegral_mono fun y => ih y t
  | exp e next ih => exact lintegral_mono fun y => ih y (t + e.dur)

end GTree

/-- Admissibility of a Gaussian protocol transports along a relabelling of the answers. -/
theorem IsGaussProtocol.map {α β : Type} {z S : ℝ} {sig : (ℕ → ℝ) → ℝ → ℝ} {G : GTree α}
    (hG : IsGaussProtocol z S sig G) (f : α → β) : IsGaussProtocol z S sig (G.map f) := by
  refine ⟨GTree.Valid_map f z S G 0 hG.1, GTree.Meas_map f G hG.2.1, ?_⟩
  intro g
  simpa only [GTree.acc_map] using hG.2.2 (fun a => g (f a))

/-- The indicator of a good set, transported back along the relabelling. -/
theorem indicator_comp {α β : Type} (f : α → β) (good : Set β) :
    (fun a => (good.indicator (1 : β → ENNReal)) (f a))
      = (f ⁻¹' good).indicator (1 : α → ENNReal) := by
  funext a
  by_cases h : f a ∈ good <;> simp [h]

/-- Success probability of the relabelled protocol, against the pullback of the good set. -/
theorem success_map {α β : Type} (f : α → β) (G : GTree α) (sig : (ℕ → ℝ) → ℝ → ℝ)
    (law : Measure (ℕ → ℝ)) (good : Set β) :
    success (G.map f) sig law good = success G sig law (f ⁻¹' good) := by
  simp only [success, GTree.acc_map, indicator_comp]

/-- Success probability is monotone in the good set. -/
theorem success_mono {α : Type} (G : GTree α) (sig : (ℕ → ℝ) → ℝ → ℝ)
    (law : Measure (ℕ → ℝ)) {good good' : Set α} (h : good ⊆ good') :
    success G sig law good ≤ success G sig law good' := by
  refine lintegral_mono fun m => GTree.acc_mono ?_ G (sig m) 0
  intro a
  by_cases ha : a ∈ good
  · have : a ∈ good' := h ha
    simp [ha, this]
  · simp [ha]

/-! ### The average over non-zero strings, and the Problem 14 → Problem 17 reduction -/

lemma nonzeroStrs_eq_erase {T : ℕ} :
    nonzeroStrs T = (Finset.univ : Finset (Fin T → Bool)).erase (zeroStr T) := by
  ext s; simp [nonzeroStrs]

lemma card_nonzeroStrs {T : ℕ} : (nonzeroStrs T).card = 2 ^ T - 1 := by
  rw [nonzeroStrs_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun]
  simp

lemma card_nonzeroStrs_pos {T : ℕ} (hT : 1 ≤ T) : (nonzeroStrs T).card ≠ 0 := by
  rw [card_nonzeroStrs]
  have : 1 < 2 ^ T := by
    calc (1 : ℕ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT
  omega

lemma natCast_two_pow_sub_one {T : ℕ} :
    ((2 ^ T - 1 : ℕ) : ENNReal) = (2 : ENNReal) ^ T - 1 := by
  rw [ENNReal.natCast_sub]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

lemma ENNReal_mul_div_self_cancel {k : ℕ} (hk : k ≠ 0) (c : ENNReal) :
    (k : ENNReal) * c / (k : ENNReal) = c := by
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [hk]) (by simp), one_mul]

/-- The average of a constant. -/
lemma avgNonzero_const {T : ℕ} (hT : 1 ≤ T) (c : ENNReal) :
    avgNonzero (T := T) (fun _ => c) = c := by
  unfold avgNonzero
  rw [Finset.sum_const, nsmul_eq_mul, card_nonzeroStrs, ← natCast_two_pow_sub_one]
  refine ENNReal_mul_div_self_cancel (k := 2 ^ T - 1) ?_ c
  rw [← card_nonzeroStrs]
  exact card_nonzeroStrs_pos hT

/-- The average over non-zero strings is monotone. -/
lemma avgNonzero_mono {T : ℕ} {X Y : (Fin T → Bool) → ENNReal}
    (h : ∀ s ∈ nonzeroStrs T, X s ≤ Y s) : avgNonzero X ≤ avgNonzero Y := by
  unfold avgNonzero
  exact ENNReal.div_le_div_right (Finset.sum_le_sum h) _

lemma half_two_thirds : (1/2 : ENNReal) * (2/3 + 2/3) = 2/3 := by
  have h : ((1/2 : NNReal) * (2/3 + 2/3) : NNReal) = 2/3 := by
    have h' : ((1/2 : NNReal) * (2/3 + 2/3) : ℝ) = (2/3 : ℝ) := by push_cast; norm_num
    exact NNReal.coe_injective h'
  simpa using congrArg ((↑) : NNReal → ENNReal) h

/-- The decision rule attached to a guess `s'`: "the hidden string equals `sbar`". -/
def ruleOf (T : ℕ) (s' : Fin T → Bool) : (Fin T → Bool) → Bool := fun sbar => decide (s' = sbar)

lemma ruleOf_preimage_true {T : ℕ} (sbar : Fin T → Bool) :
    ruleOf T ⁻¹' {a : (Fin T → Bool) → Bool | a sbar = true} = {s' | s' = sbar} := by
  ext s'; simp [ruleOf]

lemma ruleOf_preimage_false {T : ℕ} (sbar : Fin T → Bool) :
    ruleOf T ⁻¹' {a : (Fin T → Bool) → Bool | a sbar = false} = {s' | s' ≠ sbar} := by
  ext s'
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ruleOf, decide_eq_false_iff_not]

/-- **A Problem 14 solver yields a Problem 17 solver.**  Relabel the guess `s̃` into the decision
rule `sbar ↦ (s̃ = sbar)`.  The `sbar`-branch under the zero law is correct on `{s̃ ≠ sbar}`, which
contains the correct answer `0`, and the `sbar`-branch under the `parityLaw sbar` is correct exactly
on `{sbar}`. -/
theorem Solves17_map_of_Solves14 {T : ℕ} (hT : 1 ≤ T) {sig : (ℕ → ℝ) → ℝ → ℝ}
    {G : GTree (Fin T → Bool)} (hsol : Solves14 T sig G) :
    Solves17 T sig (G.map (ruleOf T)) := by
  unfold Solves17
  rw [← avgNonzero_const hT (2/3 : ENNReal)]
  refine avgNonzero_mono fun sbar hs => ?_
  simp only [nonzeroStrs, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [success_map, success_map, ruleOf_preimage_false, ruleOf_preimage_true]
  refine le_trans (le_of_eq half_two_thirds.symm) (mul_le_mul_right ?_ (1/2 : ENNReal))
  refine add_le_add ?_ ?_
  · refine le_trans (hsol (zeroStr T)) (success_mono G sig _ ?_)
    intro s' hs'
    simp only [Set.mem_singleton_iff] at hs'
    subst hs'
    simpa using Ne.symm hs
  · rw [show {s' : Fin T → Bool | s' = sbar} = {sbar} from by ext s'; simp]
    exact hsol sbar

/-- **Theorem 39, conjunct 1 from conjunct 2.**  If the Problem 17 lower bound holds for *every*
Gaussian protocol with squeezing bound `z` and sensing time `S` (unrestricted answer type), then so
does the Problem 14 lower bound with the same right-hand side: relabel the guesses of the Problem 14
solver into decision rules (`Solves17_map_of_Solves14`) and apply the Problem 17 bound.

So, for the purposes of Theorem 39, it is enough to prove the second conjunct: the first conjunct is
not an independent obligation, and `lemma_38` (whose tree is decision-rule typed) can serve both. -/
theorem theorem_39_conj1_of_conj2 {T : ℕ} (hT : 1 ≤ T) {z : ℝ} {φ : ℝ → ℝ}
    (h17 : ∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)),
      IsGaussProtocol z S (pulsedSig φ) G → Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) :
    ∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves14 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S := by
  intro S G hG hsol
  exact h17 S (G.map (ruleOf T)) (IsGaussProtocol.map hG (ruleOf T))
    (Solves17_map_of_Solves14 hT hsol)


/-- `avgNonzero` depends only on its argument. -/
lemma avgNonzero_congr {T : ℕ} {X Y : (Fin T → Bool) → ENNReal} (h : ∀ s, X s = Y s) :
    avgNonzero X = avgNonzero Y := by
  simp only [avgNonzero]
  rw [Finset.sum_congr rfl fun s _ => h s]

/-- Theorem 39's second conjunct (Problem 17), from `lemma_22` + `lemma_24_meas` + `lemma_38`. -/
theorem conj2_of_meas (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ)
    (hφ : IsPulseShape φ) :
    ∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S := by
  intro S G hG hsol
  classical
  obtain ⟨S', G', hG'valid, hceil, hacc⟩ :=
    lemma_22 T hT z hz φ hφ (α := (Fin T → Bool) → Bool) S G hG
  obtain ⟨F, hFvalid, hFmeas, hFid, hFswap⟩ :=
    lemma_24_meas T hT z hz (α := (Fin T → Bool) → Bool) S' G' hG'valid
  set n : ℕ := ⌈S' / T⌉₊ with hn
  have hFvalid' : F.Valid ((n * T : ℕ) : ℝ) n 0 :=
    FTree.Valid.mono (le_ceil_mul hT S') F n 0 hFvalid
  have hGF : ∀ (qq : ProbabilityMeasure (Fin T → ℝ))
      (good : Set ((Fin T → Bool) → Bool)) (goodb : ((Fin T → Bool) → Bool) → Bool)
      (_hgood : ∀ a, goodb a = true ↔ a ∈ good),
      success G (pulsedSig φ) (blockSignal T qq) good = F.succProb (vz z) qq goodb := by
    intro qq good goodb hgood
    rw [show success G (pulsedSig φ) (blockSignal T qq) good
        = success G' stepSig (blockSignal T qq) good from by
      rw [success, success]
      exact lintegral_congr fun m => (hacc m (good.indicator 1)).symm]
    exact succProb_eq_success_of_swap z qq F G' hFid (fun g => hFswap qq g) good goodb hgood
  have hsucc : (2 / 3 : ENNReal) ≤ succ26 (vz z) F (parityLaw T) := by
    have h := hsol
    simp only [Solves17] at h
    rw [succ26]
    refine le_trans h (le_of_eq (avgNonzero_congr fun sbar => ?_))
    rw [hGF (parityLaw T (zeroStr T)) {a | a sbar = false} (fun a => !(a sbar)) (by
          intro a
          cases h : a sbar <;> simp [h]),
      hGF (parityLaw T sbar) {a | a sbar = true} (fun a => a sbar) (by
          intro a
          simp)]
  have h38 := lemma_38 T hT z hz n F hFvalid' hsucc
  have hcpos : (0:ℝ) < (1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * (T : ℝ) / 90) := by
    positivity
  have hnpos : (0:ℝ) < (n : ℝ) := lt_of_lt_of_le hcpos h38
  have hnne : n ≠ 0 := by
    intro h0
    rw [h0] at hnpos
    simp at hnpos
  have hS : (T : ℝ) * ((n : ℝ) - 1) ≤ S := ceil_arith hT hceil hnne
  nlinarith [h38, hS, (by positivity : (0:ℝ) ≤ T)]

end SqueezeSense

open SqueezeSense in
/-- **Theorem 39**: the sensing-time lower bound for CV Learning Parity, by reduction to
`lemma_22`, `lemma_24_meas` and `lemma_38`. -/
theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves14 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
    (∀ (S : ℝ) (G : GTree ((Fin T → Bool) → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
      Solves17 T (pulsedSig φ) G →
      (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) :=
  ⟨theorem_39_conj1_of_conj2 hT (conj2_of_meas T hT z hz φ hφ),
    conj2_of_meas T hT z hz φ hφ⟩
