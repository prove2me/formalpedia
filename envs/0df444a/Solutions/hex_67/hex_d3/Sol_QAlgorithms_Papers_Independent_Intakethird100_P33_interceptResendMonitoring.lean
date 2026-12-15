-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P33.interceptResendMonitoring
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:59:06.02588+00:00
-- url     : https://prove2.me/submissions/35df549e-93d9-4f2b-8dce-e039f7e430f5

import Definitions.hex_d3.hex_3e.Def_QAlgorithms_Papers_Independent_Intakethird100_P33

noncomputable section

open scoped BigOperators ENNReal

open QAlgorithms.Papers.Independent.Intakethird100.P33
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity rankOne)
open QAlgorithms.Papers.Independent.Dependency50.P39 (coherentCoefficient)
open QAlgorithms.Papers.Independent.Support50.P48 (vacuumAmplitude)
open QAlgorithms.Papers.Independent.Next46.P32 (FockPOVM realFockTracePair)
open QAlgorithms.Papers.Independent.Dependency50.P34
  (TwoModeFock fockKet photonMean)
open QAlgorithms.Papers.Independent.Frontier18.P14
  (coherentPair coherentPairCoefficients)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq


open QAlgorithms.Papers.Independent.Dependency50.P33 (NuclearExpansion IsTraceClass)

section ir
variable {J : Type} [Fintype J]

lemma rw_nonneg {x : ℝ} (hx : 0 ≤ x) (o : Bool) (m : ℕ) : 0 ≤ resendWeight x o m := by
  unfold resendWeight
  have hz : 0 ≤ (if o then x else 0) := by split_ifs <;> linarith
  generalize (if o then x else 0) = z at *
  have h1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-z)
  dsimp only
  split_ifs <;> linarith

lemma rw_big (x : ℝ) (o : Bool) (m : ℕ) (hm : 2 ≤ m) : resendWeight x o m = 0 := by
  unfold resendWeight
  have : m ≠ 0 := by omega
  have : m ≠ 1 := by omega
  simp [*]

lemma rw_sum2 (x : ℝ) (o : Bool) : ∑ m ∈ Finset.range 2, resendWeight x o m = 1 := by
  simp [Finset.sum_range_succ, resendWeight]

def Wt (occ : J → Bool) (x : ℝ) (p : J → ℕ) : ℝ := ∏ j, resendWeight x (occ j) (p j)

def Sup (J : Type) [Fintype J] : Finset (J → ℕ) := Fintype.piFinset (fun _ => Finset.range 2)

lemma Wt_nonneg (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) (p : J → ℕ) : 0 ≤ Wt occ x p :=
  Finset.prod_nonneg (fun j _ => rw_nonneg hx _ _)

lemma Wt_zero (occ : J → Bool) (x : ℝ) (p : J → ℕ) (hp : p ∉ Sup J) : Wt occ x p = 0 := by
  unfold Sup at hp
  rw [Fintype.mem_piFinset] at hp
  push_neg at hp
  obtain ⟨j, hj⟩ := hp
  unfold Wt
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply rw_big
  have := Finset.mem_range.not.mp hj; omega

lemma Sup_sum (g : J → ℕ → ℝ) :
    ∑ p ∈ Sup J, ∏ k, g k (p k) = ∏ k, ∑ m ∈ Finset.range 2, g k m :=
  (Finset.prod_univ_sum (fun _ => Finset.range 2) g).symm

lemma Wt_sum (occ : J → Bool) (x : ℝ) : ∑ p ∈ Sup J, Wt occ x p = 1 := by
  unfold Wt
  rw [Sup_sum (fun k m => resendWeight x (occ k) m)]
  simp [rw_sum2]

lemma Wt_tsum (occ : J → Bool) (x : ℝ) : ∑' p, Wt occ x p = 1 := by
  rw [tsum_eq_sum (s := Sup J) (fun p hp => Wt_zero occ x p hp)]
  exact Wt_sum occ x

lemma Wt_summable (occ : J → Bool) (x : ℝ) : Summable (Wt occ x) :=
  summable_of_ne_finset_zero (s := Sup J) (fun p hp => Wt_zero occ x p hp)

lemma Wt_mean (occ : J → Bool) (x : ℝ) (i : J) :
    ∑ p ∈ Sup J, (p i : ℝ) * Wt occ x p = resendWeight x (occ i) 1 := by
  have e : ∀ p : J → ℕ, (p i : ℝ) * Wt occ x p =
      ∏ k, (resendWeight x (occ k) (p k) * (if k = i then (p k : ℝ) else 1)) := by
    intro p
    rw [Finset.prod_mul_distrib]
    simp [Wt, mul_comm]
  simp_rw [e]
  rw [Sup_sum (fun k m => resendWeight x (occ k) m * (if k = i then (m : ℝ) else 1))]
  have : ∀ k, ∑ m ∈ Finset.range 2, resendWeight x (occ k) m * (if k = i then (m : ℝ) else 1)
      = if k = i then resendWeight x (occ i) 1 else 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [Finset.sum_range_succ]
    · simp [hk, rw_sum2]
  simp_rw [this]
  simp

end ir

section ir2
variable {J : Type} [Fintype J]

lemma smul_apply' {I : Type} (c : ℂ) (f : Hilbert I) (i : I) : (c • f) i = c * f i := rfl

abbrev encJ (J : Type) [Fintype J] : Encodable (J → ℕ) := Encodable.ofCountable _

def decJ (J : Type) [Fintype J] (k : ℕ) : Option (J → ℕ) := @Encodable.decode₂ _ (encJ J) k

def leftV (occ : J → Bool) (x : ℝ) (k : ℕ) : Hilbert (J → ℕ) :=
  match decJ J k with
  | some p => (Real.sqrt (Wt occ x p) : ℂ) • lp.single 2 p (1 : ℂ)
  | none => 0

lemma decJ_eq {k : ℕ} {p : J → ℕ} (h : decJ J k = some p) : (encJ J).encode p = k :=
  (@Encodable.mem_decode₂ _ (encJ J) _ _).mp h

lemma decJ_enc (i : J → ℕ) : decJ J ((encJ J).encode i) = some i :=
  (@Encodable.mem_decode₂ _ (encJ J) _ _).mpr rfl

lemma leftV_ne (occ : J → Bool) (x : ℝ) (k : ℕ) (i : J → ℕ)
    (hk : k ≠ (encJ J).encode i) : leftV occ x k i = 0 := by
  unfold leftV
  cases hd : decJ J k with
  | none => simp
  | some p =>
    have hp : p ≠ i := by
      rintro rfl
      exact hk (decJ_eq hd).symm
    simp only [smul_apply']
    simp [lp.single_apply, Pi.single_apply, hp.symm]

lemma leftV_self (occ : J → Bool) (x : ℝ) (i : J → ℕ) :
    leftV occ x ((encJ J).encode i) = (Real.sqrt (Wt occ x i) : ℂ) • lp.single 2 i (1 : ℂ) := by
  unfold leftV
  rw [decJ_enc]

lemma leftV_norm (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ‖leftV occ x k‖ * ‖leftV occ x k‖ =
      (match decJ J k with | some p => Wt occ x p | none => 0) := by
  unfold leftV
  cases hd : decJ J k with
  | none => simp
  | some p =>
    have hs : ‖(lp.single 2 p (1:ℂ) : Hilbert (J → ℕ))‖ = 1 := by
      rw [lp.norm_single (by norm_num)]; simp
    simp only [norm_smul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [← abs_mul, Real.mul_self_sqrt (Wt_nonneg occ hx p), abs_of_nonneg (Wt_nonneg occ hx p)]

end ir2

section ir3
variable {J : Type} [Fintype J]

def Rho (occ : J → Bool) (x : ℝ) : Matrix (J → ℕ) (J → ℕ) ℂ :=
  fun p q => if p = q then ((Wt occ x p : ℝ) : ℂ) else 0

lemma Rho_trace (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) : IsTraceClass (Rho occ x) := by
  refine ⟨⟨leftV occ x, leftV occ x, ?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := (Sup J).image (encJ J).encode) ?_
    intro k hk
    rw [leftV_norm occ hx]
    cases hd : decJ J k with
    | none => rfl
    | some p =>
      have hp : p ∉ Sup J := by
        intro hps
        exact hk (Finset.mem_image.mpr ⟨p, hps, decJ_eq hd⟩)
      exact Wt_zero occ x p hp
  · intro i j
    rw [tsum_eq_single ((encJ J).encode i)]
    · rw [leftV_self]
      simp only [smul_apply', lp.single_apply, Pi.single_apply, Rho]
      by_cases h : i = j
      · subst h
        simp only [if_true, mul_one]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Wt_nonneg occ hx i)]
      · simp [h, Ne.symm h]
    · intro k hk
      rw [leftV_ne occ x k i hk]; simp

lemma Rho_density (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) : IsDensity (Rho occ x) := by
  refine ⟨Rho_trace occ hx, ?_, ?_, ?_⟩
  · intro s z
    have e : ∑ i ∈ s, ∑ j ∈ s, star (z i) * Rho occ x i j * z j =
        ((∑ i ∈ s, Wt occ x i * Complex.normSq (z i) : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Rho, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq s i, if_pos hi]
      rw [Complex.normSq_eq_conj_mul_self]
      simp [Complex.star_def]; ring
    rw [e]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Wt_nonneg occ hx i) (Complex.normSq_nonneg _))
  · simpa [Rho] using Wt_summable occ x
  · simpa [Rho] using Wt_tsum occ x

end ir3

section ir4
variable {J : Type} [Fintype J] [DecidableEq J]

lemma Rho_num (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) (i : J) :
    numberTerm (Rho occ x) i = fun p => (p i : ℝ) * Wt occ x p := by
  funext p; simp [numberTerm, Rho]

lemma Rho_num_summable (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) (i : J) :
    Summable (numberTerm (Rho occ x) i) := by
  rw [Rho_num occ hx]
  exact summable_of_ne_finset_zero (s := Sup J) (fun p hp => by rw [Wt_zero occ x p hp]; simp)

lemma Rho_num_tsum (occ : J → Bool) {x : ℝ} (hx : 0 ≤ x) (i : J) :
    ∑' p, numberTerm (Rho occ x) i p = resendWeight x (occ i) 1 := by
  rw [Rho_num occ hx]
  rw [tsum_eq_sum (s := Sup J) (fun p hp => by rw [Wt_zero occ x p hp]; simp)]
  exact Wt_mean occ x i

lemma Rho_coh (occ : J → Bool) (x : ℝ) (i j : J) (hij : i ≠ j) :
    coherenceTerm (Rho occ x) i j = fun _ => 0 := by
  funext p
  unfold coherenceTerm
  rw [if_neg hij]
  split_ifs with h
  · rfl
  · have : p ≠ Function.update (Function.update p i (p i + 1)) j (p j - 1) := by
      intro h2
      have := congrFun h2 i
      simp [Function.update_of_ne hij] at this
    simp [Rho, this]

lemma Rho_pair (occ : J → Bool) {x : ℝ} (hx : 0 < x) (i j : J) (hij : i ≠ j)
    (hi : occ i = true) (hj : occ j = true) :
    FinitePairMoments (Rho occ x) i j ∧
    monitorFlux (Rho occ x) i j 0 = (1 - Real.exp (-x)) / 2 ∧
    monitorFlux (Rho occ x) i j 1 = (1 - Real.exp (-x)) / 2 ∧
    0 < monitorFlux (Rho occ x) i j 0 + monitorFlux (Rho occ x) i j 1 ∧
    opticalVisibility (Rho occ x) i j = 0 := by
  have hx' := hx.le
  have hr : ∀ k, occ k = true → resendWeight x (occ k) 1 = 1 - Real.exp (-x) := by
    intro k hk; simp [resendWeight, hk]
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hF : ∀ port : Fin 2, monitorFlux (Rho occ x) i j port = (1 - Real.exp (-x)) / 2 := by
    intro port
    unfold monitorFlux
    rw [Rho_num_tsum occ hx' i, Rho_num_tsum occ hx' j, Rho_coh occ x i j hij, hr i hi, hr j hj]
    simp
    ring
  refine ⟨⟨Rho_num_summable occ hx' i, Rho_num_summable occ hx' j, ?_⟩, hF 0, hF 1, ?_, ?_⟩
  · rw [Rho_coh occ x i j hij]; exact summable_zero
  · rw [hF 0, hF 1]; linarith
  · unfold opticalVisibility; rw [hF 0, hF 1]; simp

end ir4

theorem solution (n : ℕ) (w : Fin n → Fin 3) (x : ℝ) (hx : 0 < x) :
    IsDensity (interceptResend w x) ∧
    ∀ i j : Fin n × Bool, i ≠ j → sourceOccupation w i = 1 → sourceOccupation w j = 1 →
      FinitePairMoments (interceptResend w x) i j ∧
      monitorFlux (interceptResend w x) i j 0 = (1 - Real.exp (-x)) / 2 ∧
      monitorFlux (interceptResend w x) i j 1 = (1 - Real.exp (-x)) / 2 ∧
      0 < monitorFlux (interceptResend w x) i j 0 + monitorFlux (interceptResend w x) i j 1 ∧
      opticalVisibility (interceptResend w x) i j = 0 := by
  have e : interceptResend w x =
      Rho (fun j : Fin n × Bool => decide (sourceOccupation w j = 1)) x := by
    funext p q
    simp only [interceptResend, Rho, Wt]
  rw [e]
  refine ⟨Rho_density _ hx.le, ?_⟩
  intro i j hij hi hj
  exact Rho_pair _ hx i j hij (by simpa using hi) (by simpa using hj)
