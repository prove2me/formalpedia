-- Prove2me | solution 1 for StabPolytopeMagic.k_lt_d
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:02:28.179474+00:00
-- url     : https://prove2.me/submissions/987198ed-0f86-46ea-b352-ea4b0aa5639e

import Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace KLD

open QAlgorithms QAlgorithms.Stabilizer

/-! ## One-qubit Paulis -/

theorem pmat_herm (p : Pauli) : (p.mat)ᴴ = p.mat := by
  cases p <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.one_apply])

/-- `i^x` for `x ∈ ZMod 4` -/
noncomputable def ipow (x : ZMod 4) : ℂ := Complex.I ^ x.val

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem ipow_add (x y : ZMod 4) : ipow (x + y) = ipow x * ipow y := by
  unfold ipow
  rw [ZMod.val_add, ← pow_add, I_pow_mod (x.val + y.val)]

theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

theorem ipow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ipow (∑ i ∈ s, f i) = ∏ i ∈ s, ipow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ipow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ipow_add, ih]

theorem ipow_norm (x : ZMod 4) : ‖ipow x‖ = 1 := by
  simp [ipow]

theorem ipow_ne_zero (x : ZMod 4) : ipow x ≠ 0 := by
  intro h; have := ipow_norm x; rw [h, norm_zero] at this; norm_num at this

theorem pmat_mul (p q : Pauli) :
    p.mat * q.mat = ipow (Pauli.mul p q).1 • (Pauli.mul p q).2.mat := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  cases p <;> cases q <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, Pauli.mul, ipow, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool, h1, h3, hI3]) <;> (try norm_num) <;> (try ring_nf) <;>
      (try simp [Complex.I_sq]) <;> (try norm_num)

theorem pmat_trace_mul (p q : Pauli) : trace (p.mat * q.mat) = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool] <;> (try norm_num)

theorem pmat_swap (a b c d : Bool) :
    ∑ p : Pauli, p.mat a b * p.mat c d = if a = d ∧ b = c then 2 else 0 := by
  have hsum : ∀ f : Pauli → ℂ, ∑ p : Pauli, f p = f .I + f .X + f .Y + f .Z := by
    intro f
    have : (Finset.univ : Finset Pauli) = {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z} := by
      ext p; cases p <;> simp
    rw [this]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try norm_num)

/-! ## Pauli strings -/

variable {n : ℕ}

theorem pauli_apply (σ : Fin n → Pauli) (y z : Qubits n) :
    pauli σ y z = ∏ q, (σ q).mat (y q) (z q) := by
  simp [pauli, pauliOps, PauliString.toMatrix]

theorem toMatrix_apply (P : PauliString n) (y z : Qubits n) :
    P.toMatrix y z = ipow P.phase * ∏ q, (P.ops q).mat (y q) (z q) := by
  simp [PauliString.toMatrix, ipow]

theorem toMatrix_eq (P : PauliString n) : P.toMatrix = ipow P.phase • pauli P.ops := by
  ext y z
  rw [toMatrix_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]

theorem complete (y z u v : Qubits n) :
    ∑ σ : Fin n → Pauli, pauli σ y z * pauli σ u v = if y = v ∧ z = u then (2 : ℂ) ^ n else 0 := by
  simp only [pauli_apply]
  have : ∀ σ : Fin n → Pauli, (∏ q, (σ q).mat (y q) (z q)) * ∏ q, (σ q).mat (u q) (v q) =
      ∏ q, ((σ q).mat (y q) (z q) * (σ q).mat (u q) (v q)) := fun σ => by
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun σ _ => this σ]
  rw [← Fintype.prod_sum (fun q (p : Pauli) => p.mat (y q) (z q) * p.mat (u q) (v q))]
  simp only [pmat_swap]
  rw [Finset.prod_ite_zero]
  by_cases h : y = v ∧ z = u
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg, if_neg h]
    intro hh
    apply h
    exact ⟨funext fun q => (hh q (Finset.mem_univ q)).1, funext fun q => (hh q (Finset.mem_univ q)).2⟩

theorem parseval (A B : Mat n) :
    ∑ σ : Fin n → Pauli, trace (pauli σ * A) * trace (pauli σ * B) = (2 : ℂ) ^ n * trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e1 : ∀ σ : Fin n → Pauli,
      (∑ y, ∑ z, pauli σ y z * A z y) * (∑ u, ∑ v, pauli σ u v * B v u) =
      ∑ y, ∑ z, ∑ u, ∑ v, (pauli σ y z * pauli σ u v) * (A z y * B v u) := by
    intro σ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ]
  rw [Finset.sum_comm]
  have e2 : ∀ y : Qubits n, ∑ σ : Fin n → Pauli, ∑ z, ∑ u, ∑ v,
      (pauli σ y z * pauli σ u v) * (A z y * B v u) = (2 : ℂ) ^ n * ∑ z, A z y * B y z := by
    intro y
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single y]
      · rw [← Finset.sum_mul, complete]
        simp
      · intro v _ hv
        rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun y _ => e2 y, ← Finset.mul_sum, Finset.sum_comm]

theorem toMatrix_mul (P Q : PauliString n) : P.toMatrix * Q.toMatrix = (P.mul Q).toMatrix := by
  ext y w
  rw [Matrix.mul_apply, toMatrix_apply]
  simp only [toMatrix_apply]
  have e : ∀ z : Qubits n, ipow P.phase * (∏ q, (P.ops q).mat (y q) (z q)) *
      (ipow Q.phase * ∏ q, (Q.ops q).mat (z q) (w q)) =
      ipow P.phase * ipow Q.phase * ∏ q, ((P.ops q).mat (y q) (z q) * (Q.ops q).mat (z q) (w q)) := by
    intro z; rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun q (c : Bool) => (P.ops q).mat (y q) c * (Q.ops q).mat c (w q))]
  have e2 : ∀ q, ∑ c : Bool, (P.ops q).mat (y q) c * (Q.ops q).mat c (w q) =
      ipow (Pauli.mul (P.ops q) (Q.ops q)).1 * (Pauli.mul (P.ops q) (Q.ops q)).2.mat (y q) (w q) := by
    intro q
    have := congrArg (fun M => M (y q) (w q)) (pmat_mul (P.ops q) (Q.ops q))
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this
  simp only [e2]
  rw [Finset.prod_mul_distrib, PauliString.mul, ipow_add, ipow_add, ipow_sum]
  ring

theorem pauli_herm (σ : Fin n → Pauli) : (pauli σ)ᴴ = pauli σ := by
  ext y z
  rw [Matrix.conjTranspose_apply, pauli_apply, pauli_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrArg (fun M => M (y q) (z q)) (pmat_herm (σ q))
  simp only [Matrix.conjTranspose_apply] at this
  exact this

theorem star_ipow (x : ZMod 4) : star (ipow x) = ipow (-x) := by
  have h1 : star (ipow x) * ipow x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ipow_norm]
    norm_num
  have h2 : ipow x * ipow (-x) = 1 := by
    rw [← ipow_add, add_neg_cancel, ipow_zero]
  calc star (ipow x) = star (ipow x) * (ipow x * ipow (-x)) := by rw [h2, mul_one]
    _ = ipow (-x) := by rw [← mul_assoc, h1, one_mul]

theorem toMatrix_conjTranspose (P : PauliString n) :
    (P.toMatrix)ᴴ = (⟨-P.phase, P.ops⟩ : PauliString n).toMatrix := by
  rw [toMatrix_eq, toMatrix_eq, Matrix.conjTranspose_smul, pauli_herm, star_ipow]

theorem toMatrix_one : (⟨0, fun _ => Pauli.I⟩ : PauliString n).toMatrix = 1 := by
  ext y z
  rw [toMatrix_apply, ipow_zero, one_mul]
  simp only [Pauli.mat, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext q; exact hh q (Finset.mem_univ q)

theorem mem_pauliGroup (U : Matrix.unitaryGroup (Qubits n) ℂ) (hU : U ∈ pauliGroup n) :
    ∃ P : PauliString n, (U : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix := by
  unfold pauliGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨⟨0, fun _ => Pauli.I⟩, by rw [toMatrix_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    refine ⟨P.mul Q, ?_⟩
    rw [Submonoid.coe_mul, hP, hQ, toMatrix_mul]
  | inv x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨⟨-P.phase, P.ops⟩, ?_⟩
    rw [← toMatrix_conjTranspose, ← hP]
    rfl

/-! ## Pure states -/

theorem sum_normSq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ y, star (ψ y) * ψ y = 1 := by
  have h := EuclideanSpace.norm_eq ψ
  rw [hψ] at h
  have h2 : ∑ y, ‖ψ y‖ ^ 2 = 1 := by
    have h3 : Real.sqrt (∑ y, ‖ψ y‖ ^ 2) ^ 2 = 1 := by rw [← h]; norm_num
    rwa [Real.sq_sqrt (by positivity)] at h3
  have e : ∀ y, star (ψ y) * ψ y = ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e]
  rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]

theorem fix_trace (M : Matrix (Qubits n) (Qubits n) ℂ) (ψ : EuclideanSpace ℂ (Qubits n))
    (hψ : ‖ψ‖ = 1) (hM : act M ψ = ψ) : trace (M * pureDensity ψ) = 1 := by
  have hv : M.mulVec (WithLp.ofLp ψ) = WithLp.ofLp ψ := by
    have := congrArg WithLp.ofLp hM
    simpa [act] using this
  rw [← sum_normSq ψ hψ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy := congrFun hv y
  simp only [Matrix.mulVec, dotProduct] at hy
  calc ∑ z, M y z * (ψ z * (starRingEnd ℂ) (ψ y))
      = (∑ z, M y z * ψ z) * (starRingEnd ℂ) (ψ y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_; ring
    _ = star (ψ y) * ψ y := by
        have : (∑ z, M y z * ψ z) = ψ y := hy
        rw [this, mul_comm]; rfl

theorem pd_herm (ψ : EuclideanSpace ℂ (Qubits n)) : (pureDensity ψ)ᴴ = pureDensity ψ := by
  ext a b
  simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]

theorem pd_mul_self (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  ext a b
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply]
  have := sum_normSq ψ hψ
  calc ∑ c, ψ a * (starRingEnd ℂ) (ψ c) * (ψ c * (starRingEnd ℂ) (ψ b))
      = ψ a * (∑ c, star (ψ c) * ψ c) * (starRingEnd ℂ) (ψ b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Complex.star_def]; ring
    _ = ψ a * (starRingEnd ℂ) (ψ b) := by rw [this, mul_one]

theorem t_real (σ : Fin n → Pauli) (ψ : EuclideanSpace ℂ (Qubits n)) :
    star (trace (pauli σ * pureDensity ψ)) = trace (pauli σ * pureDensity ψ) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pd_herm, pauli_herm,
    Matrix.trace_mul_comm]

theorem sum_t_sq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
  have h := parseval (pureDensity ψ) (pureDensity ψ)
  have htr : trace (pureDensity ψ) = 1 := by
    have := fix_trace 1 ψ hψ (by simp [act])
    rwa [Matrix.one_mul] at this
  rw [pd_mul_self ψ hψ, htr] at h
  have e : ∀ σ : Fin n → Pauli, ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      trace (pauli σ * pureDensity ψ) * trace (pauli σ * pureDensity ψ) := by
    intro σ
    have ht := t_real σ ψ
    have e1 : trace (pauli σ * pureDensity ψ) * star (trace (pauli σ * pureDensity ψ)) =
        ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← e1, ht]
  have h2 : ((∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℝ) ^ n : ℝ) := by
    rw [Complex.ofReal_sum]
    simp only [e]
    rw [h]; push_cast; ring
  exact_mod_cast h2

/-! ## Stabilizer states -/

theorem part1 (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) :
    (Finset.univ.filter fun σ : Fin n → Pauli => trace (pauli σ * pureDensity ψ) ≠ 0).card = 2 ^ n ∧
      ∀ σ : Fin n → Pauli, trace (pauli σ * pureDensity ψ) ≠ 0 →
        ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
  obtain ⟨hψ, S, hS, hcard, hfix⟩ := hst
  have htr1 : ∀ M ∈ S, trace ((M : Matrix (Qubits n) (Qubits n) ℂ) * pureDensity ψ) = 1 :=
    fun M hM => fix_trace _ ψ hψ (hfix M hM)
  have hrep : ∀ M ∈ S, ∃ P : PauliString n, (M : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix :=
    fun M hM => mem_pauliGroup M (hS.1 hM)
  have hfin : Finite S := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI : Fintype S := Fintype.ofFinite S
  let P : S → PauliString n := fun M => Classical.choose (hrep M.1 M.2)
  have hP : ∀ M : S, ((M.1 : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      ipow (P M).phase • pauli (P M).ops := fun M => by
    rw [← toMatrix_eq]; exact Classical.choose_spec (hrep M.1 M.2)
  have ht_f : ∀ M : S, ipow (P M).phase * trace (pauli (P M).ops * pureDensity ψ) = 1 := by
    intro M
    have := htr1 M.1 M.2
    rw [hP M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at this
    exact this
  have hnorm_f : ∀ M : S, ‖trace (pauli (P M).ops * pureDensity ψ)‖ = 1 := by
    intro M
    have := congrArg norm (ht_f M)
    rw [norm_mul, ipow_norm, one_mul, norm_one] at this
    exact this
  let f : S → (Fin n → Pauli) := fun M => (P M).ops
  have hinj : Function.Injective f := by
    intro M M' h
    have e1 := ht_f M
    have e2 := ht_f M'
    have h' : (P M).ops = (P M').ops := h
    rw [h'] at e1
    have ht0 : trace (pauli (P M').ops * pureDensity ψ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e2; exact zero_ne_one e2
    have hab : ipow (P M).phase = ipow (P M').phase := mul_right_cancel₀ ht0 (e1.trans e2.symm)
    apply Subtype.ext
    apply Subtype.ext
    rw [hP M, hP M', h', hab]
  set I := Finset.univ.image f with hIdef
  have hIcard : I.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hI1 : ∀ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
    intro σ hσ
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hσ
    exact hnorm_f M
  have hzero : ∀ σ ∉ I, trace (pauli σ * pureDensity ψ) = 0 := by
    have hsum := sum_t_sq ψ hψ
    rw [← Finset.sum_add_sum_compl I] at hsum
    have hIs : ∑ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [hI1 σ hσ]), Finset.sum_const, hIcard]
      simp
    have h0 : ∑ σ ∈ Iᶜ, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = 0 := by linarith
    intro σ hσ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => sq_nonneg _)).mp h0 σ
      (Finset.mem_compl.mpr hσ)
    have : ‖trace (pauli σ * pureDensity ψ)‖ = 0 := by
      rcases (sq_eq_zero_iff.mp this) with h; exact h
    exact norm_eq_zero.mp this
  have hfilter : (Finset.univ.filter fun σ : Fin n → Pauli =>
      trace (pauli σ * pureDensity ψ) ≠ 0) = I := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hσ; exact h (hzero σ hσ)
    · intro hσ h0
      have := hI1 σ hσ
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  refine ⟨by rw [hfilter, hIcard], fun σ hσ => hI1 σ ?_⟩
  rw [← hfilter]
  simpa using hσ

/-! ## Finiteness of the pure stabilizer projectors -/

theorem stab_values (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ)
    (σ : Fin n → Pauli) :
    trace (pauli σ * pureDensity ψ) = 0 ∨ trace (pauli σ * pureDensity ψ) = 1 ∨
      trace (pauli σ * pureDensity ψ) = -1 := by
  by_cases h : trace (pauli σ * pureDensity ψ) = 0
  · exact Or.inl h
  right
  have hn1 := (part1 ψ hst).2 σ h
  have hr := t_real σ ψ
  set t := trace (pauli σ * pureDensity ψ) with ht
  have him : t.im = 0 := by
    have := congrArg Complex.im hr
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre : |t.re| = 1 := by
    have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hn1
    exact hn1
  have e : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases abs_eq (zero_le_one) |>.mp hre with h1 | h1
  · left; rw [e, h1]; simp
  · right; rw [e, h1]; simp

theorem pauli_expand (M : Mat n) :
    ((2 : ℂ) ^ n) • M = ∑ σ : Fin n → Pauli, trace (pauli σ * M) • pauli σ := by
  ext a b
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e1 : ∀ σ : Fin n → Pauli, (∑ y, ∑ z, pauli σ y z * M z y) * pauli σ a b =
      ∑ y, ∑ z, (pauli σ y z * pauli σ a b) * M z y := by
    intro σ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_comm]
  have e2 : ∀ y : Qubits n, ∑ σ : Fin n → Pauli, ∑ z, (pauli σ y z * pauli σ a b) * M z y =
      ∑ z, (if y = b ∧ z = a then (2 : ℂ) ^ n else 0) * M z y := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, complete]
  rw [Finset.sum_congr rfl fun y _ => e2 y]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz; rw [if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by tauto), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The three possible values of a Pauli expectation in a pure stabilizer state. -/
def val3 : Fin 3 → ℂ := ![0, 1, -1]

theorem pureStabStates_finite : (pureStabStates n).Finite := by
  have hsub : pureStabStates n ⊆ Set.range (fun f : (Fin n → Pauli) → Fin 3 =>
      ((2 : ℂ) ^ n)⁻¹ • ∑ σ : Fin n → Pauli, val3 (f σ) • pauli σ) := by
    rintro P ⟨ψ, hst, rfl⟩
    have hv : ∀ σ : Fin n → Pauli, ∃ i : Fin 3, val3 i = trace (pauli σ * pureDensity ψ) := by
      intro σ
      rcases stab_values ψ hst σ with h | h | h
      · exact ⟨0, by rw [h]; rfl⟩
      · exact ⟨1, by rw [h]; rfl⟩
      · exact ⟨2, by rw [h]; rfl⟩
    choose f hf using hv
    refine ⟨f, ?_⟩
    simp only [hf]
    rw [← pauli_expand, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  exact (Set.finite_range _).subset hsub

end KLD

namespace KLD

open QAlgorithms QAlgorithms.Stabilizer
open scoped ComplexConjugate

/-! ## Topology and measurability -/

instance matBorel {ι : Type} [Fintype ι] : BorelSpace (Matrix ι ι ℂ) :=
  inferInstanceAs (BorelSpace (ι → ι → ℂ))

theorem STAB_isClosed (n : ℕ) : IsClosed (STAB n) :=
  (Set.Finite.isCompact_convexHull ℝ (pureStabStates_finite (n := n))).isClosed

theorem STAB_measurable (n : ℕ) : MeasurableSet (STAB n) :=
  (STAB_isClosed n).measurableSet

theorem amplitude_eq {ι : Type} {k : ℕ} (v : PureSpace ι k) (a : ι) (j : Fin k) :
    amplitude v a j = ((v.ofLp (a, j, 0) : ℝ) : ℂ) + ((v.ofLp (a, j, 1) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [amplitude]

theorem continuous_amplitude {ι : Type} {k : ℕ} (a : ι) (j : Fin k) :
    Continuous (fun v : PureSpace ι k => amplitude v a j) := by
  simp only [amplitude_eq]
  fun_prop

theorem continuous_reducedState {ι : Type} [Fintype ι] {k : ℕ} :
    Continuous (fun v : PureSpace ι k => reducedState v) := by
  apply continuous_matrix
  intro a b
  simp only [reducedState, Matrix.of_apply]
  apply continuous_finset_sum
  intro j _
  exact (continuous_amplitude a j).mul (Complex.continuous_conj.comp (continuous_amplitude b j))

/-! ## Columns of the amplitude matrix -/

/-- Column `j` of the `d × k` amplitude matrix `Ψ`. -/
noncomputable def col {ι : Type} {k : ℕ} (x : PureSpace ι k) (j : Fin k) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun a => amplitude x a j)

theorem reducedState_eq_sum {ι : Type} [Fintype ι] {k : ℕ} (x : PureSpace ι k) :
    reducedState x = ∑ j : Fin k, pureDensity (col x j) := by
  ext a b
  simp [reducedState, pureDensity, col, Matrix.sum_apply]

theorem trace_pd_pd {ι : Type} [Fintype ι] (v u : EuclideanSpace ℂ ι) :
    trace (pureDensity v * pureDensity u) = star (inner ℂ v u) * inner ℂ v u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_conj]
  ring

theorem trace_pd_pd_re {ι : Type} [Fintype ι] (v u : EuclideanSpace ℂ ι) :
    (trace (pureDensity v * pureDensity u)).re = ‖inner ℂ v u‖ ^ 2 := by
  rw [trace_pd_pd, Complex.star_def, Complex.conj_mul']
  norm_cast

/-! ## A stabilizer vector in the column space -/

variable {n : ℕ}

/-- A unit stabilizer vector representing a pure stabilizer projector. -/
noncomputable def stabVec (P : Mat n) : EuclideanSpace ℂ (Qubits n) :=
  Classical.epsilon (fun ψ => IsStabilizerState ψ ∧ P = pureDensity ψ)

theorem stabVec_spec {P : Mat n} (h : P ∈ pureStabStates n) :
    IsStabilizerState (stabVec P) ∧ P = pureDensity (stabVec P) :=
  Classical.epsilon_spec (p := fun ψ => IsStabilizerState ψ ∧ P = pureDensity ψ) h

theorem trace_stab_re {P : Mat n} (hP : P ∈ pureStabStates n) (u : EuclideanSpace ℂ (Qubits n)) :
    (trace (P * pureDensity u)).re = ‖inner ℂ (stabVec P) u‖ ^ 2 := by
  have h := (stabVec_spec hP).2
  calc (trace (P * pureDensity u)).re = (trace (pureDensity (stabVec P) * pureDensity u)).re := by
        rw [← h]
    _ = _ := trace_pd_pd_re _ _

theorem trace_smul_re (c : ℝ) (M D : Mat n) :
    (trace ((c • M) * D)).re = c * (trace (M * D)).re := by
  rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]
  rfl

theorem decomp {k : ℕ} (x : PureSpace (Qubits n) k) (hx : reducedState x ∈ STAB n) :
    ∃ P ∈ pureStabStates n, stabVec P ∈ Submodule.span ℂ (Set.range (col x)) := by
  classical
  have hfin := pureStabStates_finite (n := n)
  set F := hfin.toFinset with hFdef
  have hF : (↑F : Set (Mat n)) = pureStabStates n := hfin.coe_toFinset
  rw [STAB, ← hF, Finset.mem_convexHull] at hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  rw [Finset.centerMass, hw1, inv_one, one_smul] at hwx
  obtain ⟨P, hPF, hPpos⟩ : ∃ P ∈ F, 0 < w P := by
    by_contra hcon
    push_neg at hcon
    have : ∑ i ∈ F, w i ≤ 0 := Finset.sum_nonpos hcon
    linarith
  have hP : P ∈ pureStabStates n := by rw [← hF]; exact hPF
  refine ⟨P, hP, ?_⟩
  by_contra hnot
  set K := Submodule.span ℂ (Set.range (col x)) with hK
  set φ := stabVec P with hφ
  set u := φ - K.starProjection φ with hu
  have huK : u ∈ Kᗮ := K.sub_starProjection_mem_orthogonal φ
  have hcol : ∀ j, inner ℂ (col x j) u = 0 := fun j =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j)) huK
  have hu0 : u ≠ 0 := by
    intro h0
    apply hnot
    have : φ = K.starProjection φ := sub_eq_zero.mp h0
    rw [this]; exact K.starProjection_apply_mem φ
  have hφu : inner ℂ φ u ≠ 0 := by
    have e : φ = u + K.starProjection φ := by rw [hu]; abel
    rw [e, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem φ) huK, add_zero]
    exact inner_self_ne_zero.mpr hu0
  have key : (trace ((∑ i ∈ F, w i • id i) * pureDensity u)).re =
      (trace (reducedState x * pureDensity u)).re := by rw [hwx]
  rw [reducedState_eq_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum] at key
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum] at key
  simp only [id, trace_smul_re, trace_pd_pd_re, hcol, norm_zero] at key
  have hterm : ∀ i ∈ F, 0 ≤ w i * (trace (i * pureDensity u)).re := by
    intro i hi
    have hi' : i ∈ pureStabStates n := by rw [← hF]; exact hi
    rw [trace_stab_re hi']
    exact mul_nonneg (hw0 i hi) (sq_nonneg _)
  have hsum0 : ∑ i ∈ F, w i * (trace (i * pureDensity u)).re = 0 := by
    rw [key]; simp
  have hP0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 P hPF
  rw [trace_stab_re hP] at hP0
  have : 0 < w P * ‖inner ℂ (stabVec P) u‖ ^ 2 := by
    apply mul_pos hPpos
    have : ‖inner ℂ φ u‖ ≠ 0 := norm_ne_zero_iff.mpr hφu
    positivity
  linarith

end KLD

namespace KLD

open QAlgorithms
open scoped ComplexConjugate

/-! ## The column-space event is Lebesgue-null when `k < d` -/

section Null

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Real and imaginary part, indexed by `Fin 2`. -/
noncomputable def cpart (z : ℂ) (r : Fin 2) : ℝ := if r = 0 then z.re else z.im

theorem differentiable_amplitude (a : ι) (j : Fin k) :
    Differentiable ℝ (fun v : PureSpace ι k => amplitude v a j) := by
  simp only [amplitude_eq]; fun_prop

theorem differentiable_cpart {f : PureSpace ι k → ℂ} (hf : Differentiable ℝ f) (r : Fin 2) :
    Differentiable ℝ (fun x => cpart (f x) r) := by
  by_cases hr : r = 0
  · simp only [cpart, hr, if_true]; fun_prop
  · simp only [cpart, hr, if_false]; fun_prop

/-- Replace column `j₀` by `b φ + Σ_{j ≠ j₀} b_j ψ_j`, the coefficients `b_j` being read off the
entries `e j` of column `j₀` itself. -/
noncomputable def Fmap (φ : EuclideanSpace ℂ ι) (e : Fin k → ι) (j₀ : Fin k) (x : PureSpace ι k) :
    PureSpace ι k :=
  WithLp.toLp 2 (fun p : ι × Fin k × Fin 2 =>
    if p.2.1 = j₀ then
      cpart (amplitude x (e j₀) j₀ * φ p.1 +
        ∑ j ∈ Finset.univ.erase j₀, amplitude x (e j) j₀ * amplitude x p.1 j) p.2.2
    else x.ofLp p)

theorem differentiable_Fmap (φ : EuclideanSpace ℂ ι) (e : Fin k → ι) (j₀ : Fin k) :
    Differentiable ℝ (Fmap φ e j₀) := by
  rw [differentiable_euclidean]
  intro p
  obtain ⟨a, j, r⟩ := p
  by_cases hj : j = j₀
  · simp only [Fmap, hj, if_true]
    apply differentiable_cpart
    apply Differentiable.add
    · exact (differentiable_amplitude _ _).mul (differentiable_const _)
    · apply Differentiable.fun_sum
      intro j _
      exact (differentiable_amplitude _ _).mul (differentiable_amplitude _ _)
  · simp only [Fmap, hj, if_false]
    fun_prop

theorem hyperplane_null (p : ι × Fin k × Fin 2) :
    volume {x : PureSpace ι k | x.ofLp p = 0} = 0 := by
  let L : PureSpace ι k →ₗ[ℝ] ℝ := (EuclideanSpace.proj p : PureSpace ι k →L[ℝ] ℝ)
  have hset : {x : PureSpace ι k | x.ofLp p = 0} = (LinearMap.ker L : Set (PureSpace ι k)) := by
    ext x; simp [L]
  rw [hset]
  apply Measure.addHaar_submodule
  intro htop
  have : (EuclideanSpace.single p (1 : ℝ) : PureSpace ι k) ∈ LinearMap.ker L := by
    rw [htop]; trivial
  simp [L] at this

theorem Zset_subset (φ : EuclideanSpace ℂ ι) (hφ : φ ≠ 0) (e : Fin k → ι)
    (he : Function.Injective e) (a₀ : ι) (ha₀ : ∀ j, e j ≠ a₀) :
    {x : PureSpace ι k | φ ∈ Submodule.span ℂ (Set.range (col x))} ⊆
      ⋃ j₀ : Fin k, Fmap φ e j₀ '' {x | x.ofLp (a₀, j₀, 0) = 0} := by
  intro x hx
  rw [Set.mem_setOf_eq, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c j₀ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    rw [← hc]
    simp [h]
  rw [Set.mem_iUnion]
  refine ⟨j₀, ?_⟩
  set β : Fin k → ℂ := fun j => if j = j₀ then (c j₀)⁻¹ else -(c j / c j₀) with hβ
  set γ : ι → ℂ := fun a => ∑ j, if a = e j then β j else 0 with hγ
  set x' : PureSpace ι k := WithLp.toLp 2 (fun p : ι × Fin k × Fin 2 =>
      if p.2.1 = j₀ then cpart (γ p.1) p.2.2 else x.ofLp p) with hx'
  have hγe : ∀ j, γ (e j) = β j := by
    intro j
    simp only [hγ, he.eq_iff]
    rw [Finset.sum_ite_eq]
    simp
  have hγa₀ : γ a₀ = 0 := by
    simp only [hγ]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun h => ha₀ j h.symm)]
  have hamp' : ∀ a j, amplitude x' a j = if j = j₀ then γ a else amplitude x a j := by
    intro a j
    by_cases hj : j = j₀
    · rw [if_pos hj]
      apply Complex.ext <;> simp [amplitude, hx', hj, cpart]
    · rw [if_neg hj]
      apply Complex.ext <;> simp [amplitude, hx', hj]
  have hφa : ∀ a, φ.ofLp a = ∑ j, c j * amplitude x a j := by
    intro a
    have := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp a) hc
    simp only at this
    rw [← this]
    simp [col]
  refine ⟨x', ?_, ?_⟩
  · show x'.ofLp (a₀, j₀, 0) = 0
    simp [hx', cpart, hγa₀]
  · ext p
    obtain ⟨a, j, r⟩ := p
    by_cases hj : j = j₀
    · subst hj
      simp only [Fmap, if_true]
      have hexpr : amplitude x' (e j) j * φ.ofLp a +
          ∑ j' ∈ Finset.univ.erase j, amplitude x' (e j') j * amplitude x' a j' =
          amplitude x a j := by
        rw [hamp', if_pos rfl, hγe, hβ]
        simp only [if_true]
        have hs : ∀ j' ∈ Finset.univ.erase j, amplitude x' (e j') j * amplitude x' a j' =
            -(c j' / c j) * amplitude x a j' := by
          intro j' hj'
          have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
          rw [hamp', if_pos rfl, hγe, hamp', if_neg hne, hβ]
          simp only [if_neg hne]
        rw [Finset.sum_congr rfl hs, hφa, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have h2 : ∑ j' ∈ Finset.univ.erase j, -(c j' / c j) * amplitude x a j' =
            -(c j)⁻¹ * ∑ j' ∈ Finset.univ.erase j, c j' * amplitude x a j' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          ring
        rw [h2]
        field_simp
        ring
      rw [hexpr]
      fin_cases r <;> simp [cpart, amplitude]
    · simp [Fmap, hj, hx']

theorem Zset_null (φ : EuclideanSpace ℂ ι) (hφ : φ ≠ 0) (hk : k < Fintype.card ι) :
    volume {x : PureSpace ι k | φ ∈ Submodule.span ℂ (Set.range (col x))} = 0 := by
  obtain ⟨e'⟩ : Nonempty (Fin (k + 1) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk)
  let e : Fin k → ι := fun j => e' (Fin.castSucc j)
  have he : Function.Injective e := fun a b h => Fin.castSucc_injective _ (e'.injective h)
  have ha₀ : ∀ j, e j ≠ e' (Fin.last k) := fun j h =>
    (Fin.castSucc_lt_last j).ne (e'.injective h)
  apply measure_mono_null (Zset_subset φ hφ e he _ ha₀)
  apply measure_iUnion_null
  intro j₀
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (differentiable_Fmap φ e j₀).differentiableOn (hyperplane_null _)

end Null

end KLD

namespace KLD

open QAlgorithms

theorem col_smul {ι : Type} [Fintype ι] {k : ℕ} (t : ℝ) (x : PureSpace ι k) (j : Fin k) :
    col (t • x) j = (t : ℂ) • col x j := by
  ext a
  simp only [col, PiLp.smul_apply, WithLp.ofLp_smul]
  apply Complex.ext <;> simp [amplitude]

theorem Zset_smul {ι : Type} [Fintype ι] {k : ℕ} {φ : EuclideanSpace ℂ ι} {x : PureSpace ι k}
    (t : ℝ) (ht : t ≠ 0) (hx : φ ∈ Submodule.span ℂ (Set.range (col x))) :
    φ ∈ Submodule.span ℂ (Set.range (col (t • x))) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c, hc⟩ := hx
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine ⟨fun j => c j / t, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [col_smul, smul_smul]
  congr 1
  field_simp

end KLD

open scoped Pointwise

/-- Regime `k < d` (proof of Theorem 3), arXiv:2609.03944v3, p. 9. If `k < d` then
`Pr_{ρ∼π_{d,k}}[ρ ∈ STAB_n] = 0`. -/
theorem solution (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k < 2 ^ n) :
    inducedMeasure (QAlgorithms.Qubits n) k (STAB n) = 0 := by
  classical
  have hg : Measurable (fun v : Metric.sphere (0 : PureSpace (QAlgorithms.Qubits n) k) 1 =>
      reducedState v.1) :=
    (KLD.continuous_reducedState.comp continuous_subtype_val).measurable
  have hS := KLD.STAB_measurable n
  have hpre : MeasurableSet ((fun v : Metric.sphere (0 : PureSpace (QAlgorithms.Qubits n) k) 1 =>
      reducedState v.1) ⁻¹' STAB n) := hg hS
  have hnull : volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' ((fun v : Metric.sphere
      (0 : PureSpace (QAlgorithms.Qubits n) k) 1 => reducedState v.1) ⁻¹' STAB n) :
      Set (PureSpace (QAlgorithms.Qubits n) k))) = 0 := by
    have hcount : (pureStabStates n).Countable := KLD.pureStabStates_finite.countable
    apply measure_mono_null (t := ⋃ P ∈ pureStabStates n,
      {x : PureSpace (QAlgorithms.Qubits n) k |
        KLD.stabVec P ∈ Submodule.span ℂ (Set.range (KLD.col x))})
    · intro y hy
      rw [Set.mem_smul] at hy
      obtain ⟨t, ht, y', hy', rfl⟩ := hy
      obtain ⟨v, hv, rfl⟩ := hy'
      obtain ⟨P, hP, hPv⟩ := KLD.decomp v.1 hv
      rw [Set.mem_iUnion₂]
      exact ⟨P, hP, KLD.Zset_smul t (ne_of_gt ht.1) hPv⟩
    · rw [measure_biUnion_null_iff hcount]
      intro P hP
      apply KLD.Zset_null
      · intro h0
        have h1 : ‖KLD.stabVec P‖ = 1 := (KLD.stabVec_spec hP).1.1
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      · simpa using hkd
  unfold inducedMeasure uniformSphere
  rw [Measure.map_apply hg hS, Measure.smul_apply, Measure.toSphere_apply' _ hpre, hnull,
    mul_zero, smul_zero]
