-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.gameSC_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:02:18.594963+00:00
-- url     : https://prove2.me/submissions/5a737a06-714a-447e-a646-790ff2d2cfcf

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC
import Theorems.hex_98.hex_8d.Thm_SuperactivatedCheating_StateConversion_conversion_criterion
import Theorems.hex_28.hex_a9.Thm_SuperactivatedCheating_StateConversion_tensor_power_factorization
import Theorems.hex_e5.hex_d8.Thm_SuperactivatedCheating_StateConversion_one_copy_no_factorization
import Theorems.hex_86.hex_0b.Thm_SuperactivatedCheating_StateConversion_localValue_attained
import Theorems.hex_fb.hex_59.Thm_SuperactivatedCheating_StateConversion_perfect_strategy_of_factorization

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SuperactivatedCheating.StateConversion.WitnessAux

open SuperactivatedCheating.StateConversion
open scoped Matrix ComplexConjugate Kronecker

variable {A B R a b : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype a] [Fintype b]
  [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq a] [DecidableEq b]

theorem conj_pure_eq {m n : Type} [Fintype m] [Fintype n] (K : Matrix m n ℂ) (ψ : n → ℂ) :
    K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext o o'
  simp only [Matrix.mul_apply, pureState, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [RCLike.star_def]
  ring

theorem outputState_eq_sum (ψ : A × B × R → ℂ) (S : LocalStrategy A B a b) :
    outputState ψ S = ∑ jk : Fin S.mA × Fin S.mB,
      pureState (tensorKraus R (S.E jk.1) (S.F jk.2) *ᵥ ψ) := by
  unfold outputState QAlgorithms.krausApply
  exact Finset.sum_congr rfl fun jk _ => conj_pure_eq _ _

theorem tensorKraus_eq (K : Matrix a A ℂ) (L : Matrix b B ℂ) :
    tensorKraus R K L = K ⊗ₖ (L ⊗ₖ (1 : Matrix R R ℂ)) := by
  ext o i
  simp [tensorKraus, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem sum_kron {ι l m n p : Type} [Fintype ι] (M : ι → Matrix l m ℂ) (N : Matrix n p ℂ) :
    (∑ j, M j) ⊗ₖ N = ∑ j, (M j ⊗ₖ N) := by
  ext x y
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum {ι l m n p : Type} [Fintype ι] (M : Matrix l m ℂ) (N : ι → Matrix n p ℂ) :
    M ⊗ₖ (∑ j, N j) = ∑ j, (M ⊗ₖ N j) := by
  ext x y
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem tensorKraus_complete (S : LocalStrategy A B a b) :
    ∑ jk : Fin S.mA × Fin S.mB,
      (tensorKraus R (S.E jk.1) (S.F jk.2))ᴴ * tensorKraus R (S.E jk.1) (S.F jk.2) = 1 := by
  have hE := S.isKraus_E
  have hF := S.isKraus_F
  unfold QAlgorithms.IsKrausFamily at hE hF
  simp only [tensorKraus_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [Fintype.sum_prod_type]
  simp only [← kron_sum, ← sum_kron, hE, hF, Matrix.one_kronecker_one]

/-- `Σ_x ‖v x‖²` as a complex number. -/
theorem sum_mul_conj {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v) = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sum_norm_sq_kraus (ψ : A × B × R → ℂ) (S : LocalStrategy A B a b) :
    ∑ jk : Fin S.mA × Fin S.mB, ∑ o, ‖(tensorKraus R (S.E jk.1) (S.F jk.2) *ᵥ ψ) o‖ ^ 2 =
      ∑ x, ‖ψ x‖ ^ 2 := by
  have key : ∀ (K : Matrix (a × b × R) (A × B × R) ℂ),
      star (K *ᵥ ψ) ⬝ᵥ (K *ᵥ ψ) = star ψ ⬝ᵥ ((Kᴴ * K) *ᵥ ψ) := by
    intro K
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (v := star ψ), ← Matrix.star_mulVec]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← sum_mul_conj, key]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, tensorKraus_complete, Matrix.one_mulVec]

/-- The trace of `|φ⟩⟨φ| · |w⟩⟨w|` is `|⟨φ, w⟩|²`. -/
theorem trace_pure_mul_pure {ι : Type} [Fintype ι] (φ w : ι → ℂ) :
    (Matrix.trace (pureState φ * pureState w)).re = ‖star φ ⬝ᵥ w‖ ^ 2 := by
  have : Matrix.trace (pureState φ * pureState w) =
      (star φ ⬝ᵥ w) * conj (star φ ⬝ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, Matrix.of_apply,
      dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem winProb_pure (G : QuantumGame A B R a b) (φ : a × b × R → ℂ)
    (hacc : G.acc = pureState φ) (S : LocalStrategy A B a b) :
    winProb G S = ∑ jk : Fin S.mA × Fin S.mB,
      ‖star φ ⬝ᵥ (tensorKraus R (S.E jk.1) (S.F jk.2) *ᵥ G.ψ)‖ ^ 2 := by
  unfold winProb
  rw [outputState_eq_sum, hacc, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun jk _ => trace_pure_mul_pure _ _

/-- Pythagoras: for a unit vector `φ`, `‖w - ⟨φ,w⟩φ‖² = ‖w‖² - |⟨φ,w⟩|²`. -/
theorem pythag {ι : Type} [Fintype ι] (φ w : ι → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) :
    ∑ x, ‖w x - (star φ ⬝ᵥ w) * φ x‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 - ‖star φ ⬝ᵥ w‖ ^ 2 := by
  set c := star φ ⬝ᵥ w
  apply Complex.ofReal_injective
  have h1 : ((∑ x, ‖w x - c * φ x‖ ^ 2 : ℝ) : ℂ) =
      star (w - c • φ) ⬝ᵥ (w - c • φ) := by
    rw [sum_mul_conj]; simp [smul_eq_mul]
  have hφ' : star φ ⬝ᵥ φ = 1 := by rw [sum_mul_conj, hφ]; simp
  have hc : star w ⬝ᵥ φ = conj c := by
    simp only [c, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      Complex.conj_conj]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, Complex.ofReal_sub, ← sum_mul_conj]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hφ', hc, smul_eq_mul]
  have : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this]
  simp only [RCLike.star_def, c]
  ring

theorem norm_dot_le {ι : Type} [Fintype ι] (φ w : ι → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) :
    ‖star φ ⬝ᵥ w‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2 := by
  have := pythag φ w hφ
  have h0 : 0 ≤ ∑ x, ‖w x - (star φ ⬝ᵥ w) * φ x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem eq_of_norm_dot_eq {ι : Type} [Fintype ι] (φ w : ι → ℂ) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1)
    (h : ‖star φ ⬝ᵥ w‖ ^ 2 = ∑ x, ‖w x‖ ^ 2) : w = (star φ ⬝ᵥ w) • φ := by
  have := pythag φ w hφ
  rw [h, sub_self] at this
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 this x
    (Finset.mem_univ _)
  have : w x - (star φ ⬝ᵥ w) * φ x = 0 := by
    simpa using hx
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination this

/-- For a game with pure accepting projection `|φ⟩⟨φ|` (unit `φ`) and unit question vector,
every strategy wins with probability at most `1`. -/
theorem winProb_le_one (G : QuantumGame A B R a b) (φ : a × b × R → ℂ)
    (hacc : G.acc = pureState φ) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) (hψ : ∑ x, ‖G.ψ x‖ ^ 2 = 1)
    (S : LocalStrategy A B a b) : winProb G S ≤ 1 := by
  rw [winProb_pure G φ hacc, ← hψ, ← sum_norm_sq_kraus G.ψ S]
  exact Finset.sum_le_sum fun jk _ => norm_dot_le φ _ hφ

/-- If such a strategy wins with probability `1`, its output is exactly `|φ⟩⟨φ|`. -/
theorem output_eq_of_winProb_eq_one (G : QuantumGame A B R a b) (φ : a × b × R → ℂ)
    (hacc : G.acc = pureState φ) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) (hψ : ∑ x, ‖G.ψ x‖ ^ 2 = 1)
    (S : LocalStrategy A B a b) (h1 : winProb G S = 1) : outputState G.ψ S = pureState φ := by
  set w := fun jk : Fin S.mA × Fin S.mB => tensorKraus R (S.E jk.1) (S.F jk.2) *ᵥ G.ψ
  have hsum := sum_norm_sq_kraus G.ψ S
  rw [hψ] at hsum
  rw [winProb_pure G φ hacc] at h1
  have hle : ∀ jk, ‖star φ ⬝ᵥ w jk‖ ^ 2 ≤ ∑ o, ‖w jk o‖ ^ 2 := fun jk => norm_dot_le φ _ hφ
  have heq : ∀ jk, ‖star φ ⬝ᵥ w jk‖ ^ 2 = ∑ o, ‖w jk o‖ ^ 2 := by
    have hz : ∑ jk, (∑ o, ‖w jk o‖ ^ 2 - ‖star φ ⬝ᵥ w jk‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]; simp only [w] at hsum h1 ⊢; linarith
    intro jk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun jk _ => sub_nonneg.2 (hle jk))).1 hz jk
      (Finset.mem_univ _)
    linarith
  have hw : ∀ jk, w jk = (star φ ⬝ᵥ w jk) • φ := fun jk => eq_of_norm_dot_eq φ _ hφ (heq jk)
  rw [outputState_eq_sum]
  have : ∀ jk, pureState (w jk) = ((‖star φ ⬝ᵥ w jk‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
    intro jk
    conv_lhs => rw [hw jk]
    have hc : ((‖star φ ⬝ᵥ w jk‖ ^ 2 : ℝ) : ℂ) = (star φ ⬝ᵥ w jk) * conj (star φ ⬝ᵥ w jk) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hc]
    ext x y
    simp only [pureState, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      map_mul]
    ring
  simp only [w] at this
  rw [Finset.sum_congr rfl fun jk _ => this jk, ← Finset.sum_smul]
  have : ∑ jk : Fin S.mA × Fin S.mB,
      ‖star φ ⬝ᵥ (tensorKraus R (S.E jk.1) (S.F jk.2) *ᵥ G.ψ)‖ ^ 2 = 1 := h1
  rw [← Complex.ofReal_sum, this]
  simp

end SuperactivatedCheating.StateConversion.WitnessAux


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SuperactivatedCheating.StateConversion.WitnessAux

open SuperactivatedCheating.StateConversion
open scoped Matrix ComplexConjugate

/-- The "diagonal" vector `Σᵢ √fᵢ |i,i⟩` on `I × I × R`. -/
noncomputable def diagVec {I R : Type} [DecidableEq I] (f : I → ℝ) : I × I × R → ℂ :=
  fun x => if x.1 = x.2.1 then (Real.sqrt (f x.1) : ℂ) else 0

theorem sum_norm_diagVec {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Unique R]
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ x, ‖(diagVec (R := R) f) x‖ ^ 2 = ∑ i, f i := by
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => ?_]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [diagVec, Complex.norm_real, Real.sq_sqrt (hf i), Real.norm_eq_abs, sq_abs]
  · intro j _ hj
    simp [diagVec, Ne.symm hj]
  · simp

theorem pure_diagVec_mul_self {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Unique R]
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    (Matrix.trace (pureState (diagVec (R := R) f) * pureState (diagVec (R := R) f))).re = 1 := by
  rw [trace_pure_mul_pure, sum_mul_conj, sum_norm_diagVec f hf, h1]
  simp

theorem prod_diag {n : ℕ} {X R : Type} [DecidableEq X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : (Fin n → X) × (Fin n → X) × (Fin n → R)) :
    ∏ i, (if x.1 i = x.2.1 i then (Real.sqrt (f (x.1 i)) : ℂ) else 0) =
      if x.1 = x.2.1 then (Real.sqrt (∏ i, f (x.1 i)) : ℂ) else 0 := by
  split_ifs with h
  · rw [Real.sqrt_prod _ fun i _ => hf _]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [if_pos (congrFun h i)]
  · obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ x.2.1 i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem rep_eq {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (n : ℕ) :
    (gameSC p q).rep n =
      { ψ := diagVec (R := Fin n → Unit) (vpow p n)
        acc := pureState (diagVec (R := Fin n → Unit) (vpow q n)) } := by
  unfold QuantumGame.rep
  congr 1
  · funext x
    exact prod_diag p hp x
  · ext o o'
    simp only [gameSC, pureState, Matrix.of_apply, Finset.prod_mul_distrib, ← map_prod]
    simp only [phiQ]
    rw [prod_diag q hq o, prod_diag q hq o']
    rfl

theorem pWit_nonneg : ∀ i, 0 ≤ pWit i := by
  intro i; fin_cases i <;> norm_num [pWit]

theorem pWit_prob : IsProbVec pWit := by
  refine ⟨pWit_nonneg, ?_⟩
  simp [pWit, Fin.sum_univ_succ]; norm_num

theorem qWit_prob : IsProbVec qWit := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [qWit]
  · simp [qWit, Fin.sum_univ_two]; norm_num

theorem vpow_prob {α : Type} [Fintype α] (p : α → ℝ) (hp : IsProbVec p) (n : ℕ) :
    IsProbVec (vpow p n) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hp.1 _, ?_⟩
  unfold vpow
  rw [← Fintype.prod_sum (fun _ : Fin n => p)]
  simp [hp.2]

theorem isQG_diag {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) (hp : IsProbVec p)
    (hq : IsProbVec q) (hl : 0 < l) : IsQuantumGame (gameSC p q) := by
  have hψ : ∑ x, ‖(gameSC p q).ψ x‖ ^ 2 = 1 := by
    have := sum_norm_diagVec (R := Unit) p hp.1
    rw [hp.2] at this; exact this
  have hφ : ∑ x, ‖(diagVec (R := Unit) q) x‖ ^ 2 = 1 := by
    rw [sum_norm_diagVec q hq.1, hq.2]
  have hφ' : star (diagVec (R := Unit) q) ⬝ᵥ diagVec (R := Unit) q = 1 := by
    rw [sum_mul_conj, hφ]; simp
  refine ⟨hψ, ?_, ?_, ⟨⟨0, hl⟩⟩, ⟨⟨0, hl⟩⟩⟩
  · ext i j
    simp [gameSC, pureState, Matrix.conjTranspose_apply, mul_comm]
  · show pureState (diagVec (R := Unit) q) * pureState (diagVec (R := Unit) q) =
      pureState (diagVec (R := Unit) q)
    ext i j
    simp only [Matrix.mul_apply, pureState, Matrix.of_apply]
    have : ∑ x, diagVec (R := Unit) q i * conj (diagVec (R := Unit) q x) *
        (diagVec (R := Unit) q x * conj (diagVec (R := Unit) q j)) =
        diagVec (R := Unit) q i * conj (diagVec (R := Unit) q j) *
          (star (diagVec (R := Unit) q) ⬝ᵥ diagVec (R := Unit) q) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.star_apply, RCLike.star_def]; ring
    rw [this, hφ', mul_one]

theorem localValue_eq_one_of {A B R a b : Type} [Fintype A] [Fintype B] [Fintype R] [Fintype a]
    [Fintype b] [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq a] [DecidableEq b]
    (G : QuantumGame A B R a b) (hle : ∀ S, winProb G S ≤ 1)
    (S : LocalStrategy A B a b) (hS : winProb G S = 1) : localValue G = 1 := by
  unfold localValue
  refine IsGreatest.csSup_eq ⟨⟨S, hS⟩, ?_⟩
  rintro _ ⟨S', rfl⟩
  exact hle S'

end SuperactivatedCheating.StateConversion.WitnessAux

open SuperactivatedCheating.StateConversion SuperactivatedCheating.StateConversion.WitnessAux in
theorem solution :
    IsQuantumGame (gameSC pWit qWit) ∧ localValue (gameSC pWit qWit) < 1 ∧
      ∀ n ≥ 2, localValue ((gameSC pWit qWit).rep n) = 1 := by
  have hQG : IsQuantumGame (gameSC pWit qWit) := isQG_diag pWit qWit pWit_prob qWit_prob two_pos
  have hφ : ∑ x, ‖(diagVec (R := Unit) qWit) x‖ ^ 2 = 1 := by
    rw [sum_norm_diagVec qWit qWit_prob.1, qWit_prob.2]
  refine ⟨hQG, ?_, ?_⟩
  · obtain ⟨S, hmax, hval⟩ := localValue_attained (gameSC pWit qWit) hQG
    rw [← hval]
    have hle := winProb_le_one (gameSC pWit qWit) (diagVec (R := Unit) qWit) rfl hφ hQG.1 S
    refine lt_of_le_of_ne hle fun h1 => ?_
    have hout := output_eq_of_winProb_eq_one (gameSC pWit qWit) (diagVec (R := Unit) qWit) rfl
      hφ hQG.1 S h1
    obtain ⟨d, r, hr, heq⟩ :=
      (conversion_criterion pWit qWit pWit_prob qWit_prob).1 ⟨S, hout⟩
    exact one_copy_no_factorization d r hr heq
  · intro n hn
    obtain ⟨d, r, hr, heq⟩ := tensor_power_factorization n hn
    have hpn := vpow_prob pWit pWit_prob n
    have hqn := vpow_prob qWit qWit_prob n
    rw [rep_eq pWit qWit pWit_nonneg qWit_prob.1 n]
    obtain ⟨S, hS⟩ := perfect_strategy_of_factorization (R := Fin n → Unit) (vpow pWit n)
      (vpow qWit n) hpn.1 hqn r hr heq
    have hφn : ∑ x, ‖(diagVec (R := Fin n → Unit) (vpow qWit n)) x‖ ^ 2 = 1 := by
      rw [sum_norm_diagVec _ hqn.1, hqn.2]
    have hψn : ∑ x, ‖(diagVec (R := Fin n → Unit) (vpow pWit n)) x‖ ^ 2 = 1 := by
      rw [sum_norm_diagVec _ hpn.1, hpn.2]
    refine localValue_eq_one_of
      (G := { ψ := diagVec (R := Fin n → Unit) (vpow pWit n)
              acc := pureState (diagVec (R := Fin n → Unit) (vpow qWit n)) })
      (fun S' => winProb_le_one
        (G := { ψ := diagVec (R := Fin n → Unit) (vpow pWit n)
                acc := pureState (diagVec (R := Fin n → Unit) (vpow qWit n)) })
        (diagVec (R := Fin n → Unit) (vpow qWit n)) rfl hφn hψn S') S ?_
    unfold winProb
    exact (congrArg (fun M => (Matrix.trace (pureState
      (diagVec (R := Fin n → Unit) (vpow qWit n)) * M)).re) hS).trans
      (pure_diagVec_mul_self _ hqn.1 hqn.2)
