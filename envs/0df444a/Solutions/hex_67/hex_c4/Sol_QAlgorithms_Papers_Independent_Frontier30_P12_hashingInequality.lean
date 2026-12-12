-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Frontier30.P12.hashingInequality
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:33:24.58964+00:00
-- url     : https://prove2.me/submissions/b70d2ee4-77b8-4572-a975-b8abbb4525af

import Theorems.hex_69.hex_9c.Thm_WildeQIT_Schumacher_property_15_1_1
import Theorems.hex_c8.hex_4d.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_lemmaB_3
import Theorems.hex_96.hex_43.Thm_QAlgorithms_Papers_Independent_Advance50_P05_positiveOperatorFidelityLowerBound
import Theorems.hex_76.hex_61.Thm_QAlgorithms_Papers_Independent_Intake100_P01_trace_norm_hilbert_schmidt
import Definitions.hex_4d.hex_28.Def_QAlgorithms_Papers_Independent_Frontier30_P12

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Kronecker MatrixOrder
open Filter Topology
open QAlgorithms (IsDensityMatrix IsKrausFamily)
open QAlgorithms.Papers.Independent.Frontier30.P12
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Information100.P22 (bell)

attribute [local instance] Classical.decEq Classical.propDecidable

private def discardKraus {I : Type} [Fintype I] (t : Fin (Fintype.card I)) :
    Matrix (Fin 1) I ℂ :=
  fun _ i => if i = (Fintype.equivFin I).symm t then 1 else 0

private theorem discardKraus_complete (I : Type) [Fintype I] :
    IsKrausFamily (discardKraus (I := I)) := by
  classical
  unfold IsKrausFamily
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one]
  classical
  calc
    (∑ t : Fin (Fintype.card I), conj (discardKraus t 0 x) * discardKraus t 0 y) =
        ∑ i : I, (if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0) := by
      refine Eq.trans ?_ ((Fintype.equivFin I).symm.sum_comp
          (fun i : I => (if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0)))
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : x = (Fintype.equivFin I).symm t <;> simp [discardKraus, h]
    _ = (1 : Op I) x y := by
      rw [Finset.sum_eq_single x]
      · by_cases h : x = y <;> simp [Matrix.one_apply, h, eq_comm]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

private def zeroRateProtocol (A B : Type) [Fintype A] [Fintype B] (n : ℕ) :
    EntProtocol A B n where
  m := 1
  alice := ⟨1, Fintype.card (Fin n → A), fun _ => discardKraus⟩
  bob := fun _ => ⟨Fintype.card (Fin n → B), discardKraus⟩

private theorem zeroRateProtocol_valid (A B : Type) [Fintype A] [Fintype B] (n : ℕ) :
    (zeroRateProtocol A B n).Valid := by
  refine ⟨Nat.one_pos, ⟨Nat.one_pos, ?_⟩, fun _ => discardKraus_complete _⟩
  change (∑ _i : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  exact discardKraus_complete _

private theorem bipCopies_trace {A B : Type} [Fintype A] [Fintype B] (rho : Op (A × B)) (n : ℕ) :
    (bipCopies rho n).trace = rho.trace ^ n := by
  classical
  let regroup : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun xy i => (xy.1 i, xy.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑ xy, ∏ i, rho (regroup xy i) (regroup xy i)) = _
  rw [regroup.sum_comp (fun z => ∏ i, rho (z i) (z i))]
  exact (Fintype.sum_pow (fun x : A × B => rho x x) n).symm

private theorem zeroRateProtocol_fidelity {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (n : ℕ) :
    eprFidelity ((zeroRateProtocol A B n).output rho) = 1 := by
  classical
  let T : Op ((Fin n → A) × (Fin n → B)) := bipCopies rho n
  let a := discardKraus (I := Fin n → A)
  let b := discardKraus (I := Fin n → B)
  change eprFidelity (m := 1) (∑ _i : Fin 1, ∑ j, ∑ k,
    (a j ⊗ₖ b k) * T * (a j ⊗ₖ b k)ᴴ) = 1
  rw [Fin.sum_univ_one]
  have hf (S : Op (Fin 1 × Fin 1)) : eprFidelity S = S.trace.re := by
    have hb (x : Fin 1 × Fin 1) : bell (Fin 1) x = 1 := by
      have : x.1 = x.2 := Subsingleton.elim _ _
      simp [bell, this]
    simp only [eprFidelity, hb, map_one, one_mul, mul_one, Matrix.trace, Matrix.diag]
    have : Unique (Fin 1 × Fin 1) := uniqueOfSubsingleton (0, 0)
    simp only [Fintype.sum_unique]
  rw [hf]
  simp only [Matrix.trace_sum]
  have htrace (j : Fin (Fintype.card (Fin n → A))) (k : Fin (Fintype.card (Fin n → B))) :
      ((a j ⊗ₖ b k) * T * (a j ⊗ₖ b k)ᴴ).trace =
        ((((a j)ᴴ * a j) ⊗ₖ ((b k)ᴴ * b k)) * T).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp_rw [htrace]
  have complete : (∑ j, ∑ k, ((a j)ᴴ * a j) ⊗ₖ ((b k)ᴴ * b k)) =
      (1 : Op ((Fin n → A) × (Fin n → B))) := by
    calc
      _ = (∑ j, (a j)ᴴ * a j) ⊗ₖ (∑ k, (b k)ᴴ * b k) := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = 1 := by
        have ha := discardKraus_complete (Fin n → A)
        have hb := discardKraus_complete (Fin n → B)
        unfold IsKrausFamily at ha hb
        rw [ha, hb]
        ext x y
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;> simp [Prod.ext_iff, h₁, h₂]
  have hsum : (∑ j, ∑ k, ((((a j)ᴴ * a j) ⊗ₖ ((b k)ᴴ * b k)) * T).trace) = T.trace := by
    simp_rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    rw [complete, one_mul]
  rw [hsum]
  change (bipCopies rho n).trace.re = 1
  rw [bipCopies_trace, h.2, one_pow, Complex.one_re]

private theorem zeroRate_achieves {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) :
    EntAchieves rho (zeroRateProtocol A B) 0 := by
  refine ⟨zeroRateProtocol_valid A B, ?_, ?_⟩
  · simpa only [zeroRateProtocol_fidelity rho h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  · simp [zeroRateProtocol]

private theorem entCapacity_nonneg {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) : 0 ≤ entCapacity rho := by
  unfold entCapacity
  by_cases hb : BddAbove {r | ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P r}
  · exact le_csSup hb ⟨_, zeroRate_achieves rho h⟩
  · rw [Real.sSup_of_not_bddAbove hb]

/-- The hashing bound when the independent entropy difference is nonpositive. -/
private theorem hashingInequality_of_nonpos {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (hc : coherentInfo rho ≤ 0) :
    coherentInfo rho ≤ entCapacity rho :=
  hc.trans (entCapacity_nonneg rho h)

private def protocolError {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (rho : Op (A × B)) (r : ℝ) (P : EntProtocol A B n) : ℝ :=
  |eprFidelity (P.output rho) - 1| + |Real.logb 2 (P.m : ℝ) / (n : ℝ) - r|

/-- One may choose the protocols separately at each accuracy and block length.
Their combined fidelity and rate errors can then be made to converge to zero
along a single sequence. -/
private theorem entailsAchieves_of_eventual_protocols {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (r : ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ P : EntProtocol A B n, P.Valid ∧ protocolError rho r P < ε) :
    ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P r := by
  classical
  let errors (n : ℕ) : Set ℝ := {e | ∃ P : EntProtocol A B n,
    P.Valid ∧ e = protocolError rho r P}
  have errors_nonempty (n : ℕ) : (errors n).Nonempty :=
    ⟨_, zeroRateProtocol A B n, zeroRateProtocol_valid A B n, rfl⟩
  have errors_nonneg {n : ℕ} {e : ℝ} (he : e ∈ errors n) : 0 ≤ e := by
    obtain ⟨P, _, rfl⟩ := he
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have errors_bdd (n : ℕ) : BddBelow (errors n) := ⟨0, fun _ he => errors_nonneg he⟩
  have choose_protocol (n : ℕ) : ∃ P : EntProtocol A B n, P.Valid ∧
      protocolError rho r P < sInf (errors n) + 1 / ((n : ℝ) + 1) := by
    have hstep : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨e, ⟨P, hP, rfl⟩, he⟩ :=
      exists_lt_of_csInf_lt (errors_nonempty n) (lt_add_of_pos_right _ hstep)
    exact ⟨P, hP, he⟩
  choose P hP hPerror using choose_protocol
  have hinf : Tendsto (fun n => sInf (errors n)) atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [approx ε hε] with n hn
    obtain ⟨Q, hQ, hQerror⟩ := hn
    have hlower : (0 : ℝ) ≤ sInf (errors n) := le_csInf (errors_nonempty n) fun _ he => errors_nonneg he
    have hupper := csInf_le (errors_bdd n) (show protocolError rho r Q ∈ errors n from ⟨Q, hQ, rfl⟩)
    simpa [Real.dist_eq, abs_of_nonneg hlower] using hupper.trans_lt hQerror
  have hsum : Tendsto (fun n => sInf (errors n) + 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa only [add_zero] using hinf.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htotal : Tendsto (fun n => protocolError rho r (P n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun n => (hPerror n).le)
  refine ⟨P, hP, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(Metric.tendsto_nhds.mp htotal) ε hε] with n hn
    have hn' : protocolError rho r (P n) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ protocolError rho r (P n) from
        add_nonneg (abs_nonneg _) (abs_nonneg _))] using hn
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hn'
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(Metric.tendsto_nhds.mp htotal) ε hε] with n hn
    have hn' : protocolError rho r (P n) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ protocolError rho r (P n) from
        add_nonneg (abs_nonneg _) (abs_nonneg _))] using hn
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hn'

/-! Fourth-root phases and independent color labels for finite random binning. -/

section PhaseAveraging

open Complex (I)

private def phase (z : Fin 4) : ℂ := ![1, I, -1, -I] z

private theorem phase_unit (z : Fin 4) : phase z * conj (phase z) = 1 := by
  fin_cases z <;> simp [phase, Complex.I_mul_I]

private theorem phase_average_powers (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) :
    (∑ z : Fin 4, phase z ^ p * (conj (phase z)) ^ q) / 4 =
      if p = q then 1 else 0 := by
  interval_cases p <;> interval_cases q <;>
    norm_num [Fin.sum_univ_four, phase, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, pow_two, Complex.I_mul_I, mul_assoc]

private def phaseMean {J : Type} [Fintype J] (f : (J → Fin 4) → ℂ) : ℂ :=
  (∑ w, f w) / ((4 : ℂ) ^ Fintype.card J)

private theorem phaseMean_eq_product {J : Type} [Fintype J] (f : J → Fin 4 → ℂ) :
    phaseMean (fun w => ∏ j, f j (w j)) = ∏ j, (∑ z, f j z) / 4 := by
  rw [phaseMean, ← Fintype.prod_sum f, Finset.prod_div_distrib]
  simp

/-- Characters indexed by the counts of phases and conjugate phases at each site.
Only second powers are needed for the averaged quadratic error. -/
private theorem phaseMean_counts {J : Type} [Fintype J] (p q : J → ℕ)
    (hp : ∀ j, p j ≤ 2) (hq : ∀ j, q j ≤ 2) :
    phaseMean (fun w => ∏ j, phase (w j) ^ p j * (conj (phase (w j))) ^ q j) =
      if p = q then 1 else 0 := by
  rw [phaseMean_eq_product (fun j z => phase z ^ p j * (conj (phase z)) ^ q j)]
  simp_rw [phase_average_powers _ _ (hp _) (hq _)]
  classical
  by_cases heq : p = q
  · simp [heq]
  · have hne : ∃ j, p j ≠ q j := by
      by_contra! hall
      exact heq (funext hall)
    obtain ⟨j, hne⟩ := hne
    rw [if_neg heq, Finset.prod_eq_zero (Finset.mem_univ j)]
    exact if_neg hne

private def oneAt {J : Type} (j : J) (i : J) : ℕ := if i = j then 1 else 0

private theorem phase_prod_oneAt {J : Type} [Fintype J] (f : J → ℂ) (j : J) :
    (∏ i, f i ^ oneAt j i) = f j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp [oneAt]
  · intro b _ hb
    simp [oneAt, hb]
  · simp

private theorem phaseMean_pair {J : Type} [Fintype J] (a b : J) :
    phaseMean (fun w => phase (w a) * conj (phase (w b))) =
      if a = b then 1 else 0 := by
  have h := phaseMean_counts (oneAt a) (oneAt b)
    (fun j => by unfold oneAt; split <;> decide) (fun j => by unfold oneAt; split <;> decide)
  simp_rw [Finset.prod_mul_distrib, phase_prod_oneAt] at h
  have he : oneAt a = oneAt b ↔ a = b := by
    constructor
    · intro h
      have h' := congrFun h a
      by_contra hab
      simp [oneAt, hab] at h'
    · intro hab
      rw [hab]
  simpa only [he] using h

private theorem phaseMean_sum {J S : Type} [Fintype J] [Fintype S]
    (f : S → (J → Fin 4) → ℂ) :
    phaseMean (fun w => ∑ s, f s w) = ∑ s, phaseMean (f s) := by
  simp only [phaseMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem phaseMean_mul_const {J : Type} [Fintype J]
    (f : (J → Fin 4) → ℂ) (c : ℂ) :
    phaseMean (fun w => f w * c) = phaseMean f * c := by
  simp only [phaseMean, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Distinct ordered pairs give orthogonal phase characters. -/
private theorem phaseMean_offdiag_orthogonal {J : Type} [Fintype J]
    (a b c d : J) (hab : a ≠ b) (hcd : c ≠ d) :
    phaseMean (fun w => (phase (w a) * conj (phase (w b))) *
      conj (phase (w c) * conj (phase (w d)))) = if a = c ∧ b = d then 1 else 0 := by
  have hone (u i : J) : oneAt u i ≤ 1 := by unfold oneAt; split <;> decide
  have hcounts := phaseMean_counts (fun i => oneAt a i + oneAt d i)
    (fun i => oneAt b i + oneAt c i)
    (fun i => by have := hone a i; have := hone d i; omega)
    (fun i => by have := hone b i; have := hone c i; omega)
  simp_rw [pow_add, Finset.prod_mul_distrib, phase_prod_oneAt] at hcounts
  have hcountsEq : (fun i => oneAt a i + oneAt d i) =
      (fun i => oneAt b i + oneAt c i) ↔ a = c ∧ b = d := by
    constructor
    · intro h
      have hac : a = c := by
        by_contra! hne
        have h' := congrFun h a
        simp [oneAt, hab, hne] at h'
      have hbd : b = d := by
        by_contra! hne
        have h' := congrFun h b
        simp [oneAt, hab.symm, hne] at h'; omega
      exact ⟨hac, hbd⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      exact Nat.add_comm _ _
  rw [show (fun w : J → Fin 4 => (phase (w a) * conj (phase (w b))) *
        conj (phase (w c) * conj (phase (w d)))) =
      (fun w => (phase (w a) * phase (w d)) * (conj (phase (w b)) * conj (phase (w c)))) by
        funext w
        rw [map_mul, Complex.conj_conj]
        ring]
  simpa only [hcountsEq] using hcounts

end PhaseAveraging

section ColorAveraging

private def colorMean {J : Type} [Fintype J] {m : ℕ} (f : (J → Fin m) → ℂ) : ℂ :=
  (∑ w, f w) / ((m : ℂ) ^ Fintype.card J)

private theorem colorMean_eq_product {J : Type} [Fintype J] {m : ℕ} (f : J → Fin m → ℂ) :
    colorMean (fun w => ∏ j, f j (w j)) = ∏ j, (∑ z, f j z) / m := by
  rw [colorMean, ← Fintype.prod_sum f, Finset.prod_div_distrib]
  simp

private theorem colorMean_sum {J S : Type} [Fintype J] [Fintype S] {m : ℕ}
    (f : S → (J → Fin m) → ℂ) :
    colorMean (fun w => ∑ s, f s w) = ∑ s, colorMean (f s) := by
  simp only [colorMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem colorMean_mul_const {J : Type} [Fintype J] {m : ℕ}
    (f : (J → Fin m) → ℂ) (c : ℂ) :
    colorMean (fun w => f w * c) = colorMean f * c := by
  simp only [colorMean, ← Finset.sum_mul, div_mul_eq_mul_div]

private theorem colorMean_eval {J : Type} [Fintype J] {m : ℕ} (hm : 0 < m)
    (a : J) (u : Fin m → ℂ) :
    colorMean (fun w => u (w a)) = (∑ c, u c) / m := by
  classical
  let g : J → Fin m → ℂ := fun j c => if j = a then u c else 1
  have hg (w : J → Fin m) : (∏ j, g j (w j)) = u (w a) := by
    rw [Finset.prod_eq_single a]
    · simp [g]
    · intro b _ hb; simp [g, hb]
    · simp
  simp_rw [← hg]
  rw [colorMean_eq_product g, Finset.prod_eq_single a]
  · simp [g]
  · intro b _ hb
    simp [g, hb, Nat.ne_of_gt hm]
  · simp

private theorem colorMean_pair_eval {J : Type} [Fintype J] {m : ℕ} (hm : 0 < m)
    (a b : J) (hab : a ≠ b) (u v : Fin m → ℂ) :
    colorMean (fun w => u (w a) * v (w b)) = ((∑ c, u c) / m) * ((∑ c, v c) / m) := by
  classical
  let g : J → Fin m → ℂ := fun j c => (if j = a then u c else 1) * (if j = b then v c else 1)
  have hg (w : J → Fin m) : (∏ j, g j (w j)) = u (w a) * v (w b) := by
    simp only [g, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a, Finset.prod_eq_single b] <;> simp_all
  simp_rw [← hg]
  rw [colorMean_eq_product g]
  have hexpand (j : J) : (∑ z, g j z) / m =
      (if j = a then (∑ z, u z) / m else 1) * (if j = b then (∑ z, v z) / m else 1) := by
    by_cases ha : j = a
    · subst j
      simp [g, hab]
    · by_cases hb : j = b
      · simp [g, hb, hab.symm]
      · simp [g, ha, hb, Nat.ne_of_gt hm]
  simp_rw [hexpand, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single a, Finset.prod_eq_single b] <;> simp_all

private def centeredColor {m : ℕ} (x c : Fin m) : ℂ :=
  (if c = x then 1 else 0) - (m : ℂ)⁻¹

private theorem centeredColor_sum {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (∑ c, centeredColor x c) = 0 := by
  simp [centeredColor, Finset.sum_sub_distrib, Nat.ne_of_gt hm]

private theorem centeredColor_square_mean {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (∑ c, centeredColor x c * conj (centeredColor x c)) / m =
      (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hconj (c : Fin m) : conj (centeredColor x c) = centeredColor x c := by
    by_cases hc : c = x <;> simp [centeredColor, hc]
  simp_rw [hconj]
  let D (c : Fin m) : ℂ := if c = x then 1 else 0
  have hs : (∑ c, D c) = 1 := by simp [D]
  have hidem (c : Fin m) : D c ^ 2 = D c := by by_cases hc : c = x <;> simp [D, hc]
  have hexpand (c : Fin m) : centeredColor x c * centeredColor x c =
      D c - 2 * (m : ℂ)⁻¹ * D c + ((m : ℂ)⁻¹) ^ 2 := by
    have hh := hidem c
    change (D c - _) * (D c - _) = _
    linear_combination hh
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

end ColorAveraging

section Entropy

private theorem trace_cfc_eigenvalues {I : Type} [Fintype I] [DecidableEq I] (M : Op I)
    (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ i, (f (hM.eigenvalues i) : ℂ) := by
  classical
  rw [hM.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rfl

private theorem vnEntropy_eigenvalues {I : Type} [Fintype I] [DecidableEq I] (M : Op I)
    (hM : M.IsHermitian) :
    QAlgorithms.vnEntropy M = -(∑ i, hM.eigenvalues i * Real.logb 2 (hM.eigenvalues i)) := by
  classical
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_eigenvalues M hM]
  simp [Complex.re_sum]

private theorem rate_pow_floor {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => Real.logb 2 ((2 ^ ⌊r * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds r) := by
  simpa [Function.comp_def, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one] using
    (tendsto_nat_floor_mul_div_atTop hr).comp (tendsto_natCast_atTop_atTop (R := ℝ))

end Entropy

section Moments

private def coloredPhaseMean {J : Type} [Fintype J] {m : ℕ}
    (f : (J → Fin m) → (J → Fin 4) → ℂ) : ℂ :=
  colorMean fun w => phaseMean (f w)

private theorem coloredPhaseMean_sum {J S : Type} [Fintype J] [Fintype S] {m : ℕ}
    (f : S → (J → Fin m) → (J → Fin 4) → ℂ) :
    coloredPhaseMean (fun w v => ∑ s, f s w v) = ∑ s, coloredPhaseMean (f s) := by
  simp only [coloredPhaseMean, phaseMean_sum, colorMean_sum]

private theorem coloredPhaseMean_const_mul_right {J : Type} [Fintype J] {m : ℕ}
    (f : (J → Fin m) → (J → Fin 4) → ℂ) (c : ℂ) :
    coloredPhaseMean (fun w v => f w v * c) = coloredPhaseMean f * c := by
  simp only [coloredPhaseMean, phaseMean_mul_const, colorMean_mul_const]

private theorem phaseMean_const {J : Type} [Fintype J] (c : ℂ) :
    phaseMean (fun _ : J → Fin 4 => c) = c := by
  simp [phaseMean, nsmul_eq_mul, Nat.cast_pow, mul_div_cancel_left₀,
    show (4 : ℂ) ≠ 0 by norm_num]

private def branchChar {J : Type} (a b : J) (v : J → Fin 4) : ℂ :=
  phase (v a) * conj (phase (v b))

private def branchWeight {J : Type} {m : ℕ} (x y : Fin m) (a b : J) (w : J → Fin m) : ℂ :=
  if a = b then if x = y then centeredColor x (w a) else 0
  else if w a = x ∧ w b = y then 1 else 0

private def branchCoeff {J : Type} {m : ℕ} (x y : Fin m) (a b : J)
    (w : J → Fin m) (v : J → Fin 4) : ℂ := branchChar a b v * branchWeight x y a b w

private theorem branchChar_diag {J : Type} (a : J) (v : J → Fin 4) : branchChar a a v = 1 :=
  phase_unit (v a)

private theorem phaseMean_conj {J : Type} [Fintype J] (f : (J → Fin 4) → ℂ) :
    phaseMean (fun w => conj (f w)) = conj (phaseMean f) := by
  simp [phaseMean, map_div₀, map_pow, map_sum, map_ofNat]

private theorem branchCoeff_orthogonal {J : Type} [Fintype J] {m : ℕ} (hm : 0 < m)
    (x y : Fin m) (a b c d : J) :
    coloredPhaseMean (fun w v => branchCoeff x y a b w v * conj (branchCoeff x y c d w v)) =
      if (a, b) = (c, d) then
        if a = b then if x = y then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0
        else ((m : ℂ)⁻¹) ^ 2
      else 0 := by
  have rearrange (w : J → Fin m) : (fun v => branchCoeff x y a b w v * conj (branchCoeff x y c d w v)) =
      (fun v => (branchChar a b v * conj (branchChar c d v)) *
        (branchWeight x y a b w * conj (branchWeight x y c d w))) := by
    funext v
    simp only [branchCoeff, map_mul]
    ring
  simp only [coloredPhaseMean, rearrange, phaseMean_mul_const]
  by_cases hab : a = b
  · subst b
    by_cases hcd : c = d
    · subst d
      simp only [branchChar_diag, map_one, mul_one, phaseMean_const, one_mul, branchWeight,
        Prod.mk.injEq, and_self, if_true]
      by_cases hxy : x = y
      · subst y
        simp only [if_true]
        by_cases hac : a = c
        · subst c
          rw [if_pos rfl, colorMean_eval hm a (fun z => centeredColor x z * conj (centeredColor x z)),
            centeredColor_square_mean hm]
        · rw [if_neg hac, colorMean_pair_eval hm a c hac (centeredColor x)
              (fun z => conj (centeredColor x z)), centeredColor_sum hm, zero_div, zero_mul]
      · simp [hxy, colorMean]
    · have hp : phaseMean (fun v => branchChar c d v) = 0 := by
        simpa only [branchChar, if_neg hcd] using phaseMean_pair c d
      have hp' : phaseMean (fun v => conj (branchChar c d v)) = 0 := by
        rw [phaseMean_conj]
        change conj (phaseMean (fun w => branchChar c d w)) = 0
        rw [hp, map_zero]
      have hne : (a, a) ≠ (c, d) := fun e => hcd ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2)
      simp [branchChar_diag, hp', hne, colorMean]
  · by_cases hcd : c = d
    · subst d
      have hp : phaseMean (fun v => branchChar a b v) = 0 := by
        simpa only [branchChar, if_neg hab] using phaseMean_pair a b
      have hne : (a, b) ≠ (c, c) := fun e => hab ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm)
      simp [branchChar_diag, hp, hne, colorMean]
    · have hp : phaseMean (fun v => branchChar a b v * conj (branchChar c d v)) =
          if a = c ∧ b = d then 1 else 0 := phaseMean_offdiag_orthogonal a b c d hab hcd
      simp_rw [hp]
      by_cases he : (a, b) = (c, d)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simp only [and_self, if_true, one_mul, if_neg hab, branchWeight]
        have h (w : J → Fin m) : (if w a = x ∧ w b = y then 1 else 0 : ℂ) *
              conj (if w a = x ∧ w b = y then 1 else 0) =
            (if w a = x then 1 else 0) * (if w b = y then 1 else 0) := by
          by_cases ha : w a = x <;> by_cases hb : w b = y <;> simp [ha, hb]
        simp_rw [h]
        rw [colorMean_pair_eval hm a b hab (fun u => if u = x then 1 else 0)
          (fun u => if u = y then 1 else 0)]
        simp [pow_two, one_div]
      · have hne : ¬ (a = c ∧ b = d) := fun e => he (Prod.ext e.1 e.2)
        simp [he, hne, colorMean]

end Moments

section ProtocolBounds

private theorem eprFidelity_sum {L : Type} [Fintype L] {m : ℕ}
    (M : L → Op (Fin m × Fin m)) : eprFidelity (∑ l, M l) = ∑ l, eprFidelity (M l) := by
  simp only [eprFidelity, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  let f (x y : Fin m × Fin m) (l : L) :=
    (conj (bell (Fin m) x) * M l x y * bell (Fin m) y).re
  change (∑ x, ∑ y, ∑ l, f x y l) = ∑ l, ∑ x, ∑ y, f x y l
  calc
    _ = ∑ x, ∑ l, ∑ y, f x y l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem eprFidelity_nonneg {m : ℕ} (M : Op (Fin m × Fin m)) (hM : M.PosSemidef) :
    0 ≤ eprFidelity M := by
  have h := hM.re_dotProduct_nonneg (fun x => bell (Fin m) x)
  change 0 ≤ (star (fun x => bell (Fin m) x) ⬝ᵥ (M *ᵥ (fun x => bell (Fin m) x))).re at h
  simpa only [eprFidelity, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, mul_assoc] using h

private theorem eprFidelity_sub {m : ℕ} (M N : Op (Fin m × Fin m)) :
    eprFidelity (M - N) = eprFidelity M - eprFidelity N := by
  simp only [eprFidelity, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

private theorem trace_smul_one_sub_psd {J : Type} [Fintype J] (X : Op J) (hX : X.PosSemidef) :
    ((X.trace.re : ℂ) • (1 : Op J) - X).PosSemidef := by
  classical
  have hh := hX.1
  let U : Op (J) := hh.eigenvectorUnitary
  let d (i : J) : ℂ := hh.eigenvalues i
  have hspec : X = U * Matrix.diagonal d * Uᴴ := hh.spectral_theorem
  have hU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.property hh.eigenvectorUnitary)
  have hdiag (i : J) : 0 ≤ X.trace.re - hh.eigenvalues i := by
    rw [sub_nonneg, hh.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hd : (Matrix.diagonal (fun i => ((X.trace.re - hh.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨hdiag i, by simp⟩)
  have hD : (Matrix.diagonal (fun i => ((X.trace.re - hh.eigenvalues i : ℝ) : ℂ))) =
      (X.trace.re : ℂ) • 1 - Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [hij, d]
  have hP := hd.mul_mul_conjTranspose_same U
  rwa [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU, ← hspec] at hP

set_option maxHeartbeats 700000 in
private theorem eprFidelity_kronecker_le {m : ℕ} (hm : 0 < m)
    (M N : Op (Fin m)) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    eprFidelity (M ⊗ₖ N) ≤ (M.trace.re * N.trace.re) / (m : ℝ) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let s : ℝ := (Real.sqrt (m : ℝ))⁻¹
  have hs : s * s = (m : ℝ)⁻¹ := by
    rw [show s = (Real.sqrt (m : ℝ))⁻¹ from rfl, ← mul_inv, ← sq, Real.sq_sqrt hmR.le]
  have hbell (x : Fin m × Fin m) : bell (Fin m) x = if x.1 = x.2 then (s : ℂ) else 0 := by
    simp [bell, s]
  have hepr : eprFidelity (M ⊗ₖ N) = (∑ i, ∑ j, (M i j * N i j).re) / (m : ℝ) := by
    simp only [eprFidelity, Fintype.sum_prod_type, hbell, Matrix.kroneckerMap_apply, apply_ite,
      Complex.conj_ofReal, map_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have hterm (i j : Fin m) : (s : ℂ) * (M i j * N i j) * (s : ℂ) =
        (M i j * N i j) * (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
      calc
        _ = (M i j * N i j) * (s : ℂ) * (s : ℂ) := by ring
        _ = (M i j * N i j) * ((s * s : ℝ) : ℂ) := by rw [Complex.ofReal_mul, mul_assoc]
        _ = _ := by rw [hs]
    rw [div_eq_mul_inv]
    simp only [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm i j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hepr]
  apply div_le_div_of_nonneg_right _ hmR.le
  have hNT : Nᵀ.PosSemidef := hN.transpose
  have htraceReal : (Matrix.trace (((M.trace.re : ℂ) • (1 : Op (Fin m)) - M) * Nᵀ)).re ≥ 0 := by
    let K : Op (Fin m) := CFC.sqrt Nᵀ
    have hn : 0 ≤ Nᵀ := Matrix.nonneg_iff_posSemidef.mpr hNT
    have hK : Kᴴ = K := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Nᵀ)).1
    have hN' : Kᴴ * K = Nᵀ := by rw [hK, CFC.sqrt_mul_sqrt_self Nᵀ hn]
    let D : Op (Fin m) := ((M.trace.re : ℂ) • (1 : Op (Fin m)) - M)
    change 0 ≤ (D * Nᵀ).trace.re
    have htr : (D * Nᵀ).trace = (K * D * Kᴴ).trace := by
      rw [← hN']
      rw [← Matrix.mul_assoc]
      exact (Matrix.trace_mul_cycle D Kᴴ K)
    rw [htr]
    have hD : D.PosSemidef := by
      convert trace_smul_one_sub_psd M hM using 2
      ext x y
      simp only [Matrix.smul_apply, Matrix.one_apply]
      by_cases hxy : x = y <;> simp only [hxy, if_true, if_false]
    exact (Complex.nonneg_iff.mp (hD.mul_mul_conjTranspose_same K).trace_nonneg).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_transpose, Complex.sub_re] at htraceReal
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at htraceReal
  have heq : (M * Nᵀ).trace.re = ∑ i, ∑ j, (M i j * N i j).re := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum]
  linarith

end ProtocolBounds

section TensorPowers

private def wordMatrix {I J : Type} (M : Matrix I J ℂ) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → J) ℂ := fun x y => ∏ t, M (x t) (y t)

private theorem wordMatrix_mul {I J K : Type} [Fintype J]
    (M : Matrix I J ℂ) (N : Matrix J K ℂ) (n : ℕ) :
    wordMatrix (M * N) n = wordMatrix M n * wordMatrix N n := by
  classical
  ext x y
  simp only [wordMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun t j => M (x t) j * N j (y t))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

private theorem wordMatrix_conjTranspose {I J : Type} (M : Matrix I J ℂ) (n : ℕ) :
    wordMatrix Mᴴ n = (wordMatrix M n)ᴴ := by
  ext x y
  simp only [wordMatrix, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

private theorem wordMatrix_diagonal {I : Type} [DecidableEq I] (d : I → ℂ) (n : ℕ)
    [DecidableEq (Fin n → I)] :
    wordMatrix (Matrix.diagonal d) n = Matrix.diagonal (fun x => ∏ t, d (x t)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [wordMatrix]
  · simp only [Matrix.diagonal_apply_ne _ h]
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
      by_contra! hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.diagonal_apply_ne _ ht)

private theorem wordMatrix_one {I : Type} (n : ℕ) :
    wordMatrix (1 : Op I) n = 1 := by
  classical
  rw [← Matrix.diagonal_one, wordMatrix_diagonal]
  simp

private theorem wordMatrix_psd_le_one {I : Type} [Fintype I] (M : Op I)
    (hM : IsDensityMatrix M) (n : ℕ) :
    (wordMatrix M n).PosSemidef ∧ ((1 : Op (Fin n → I)) - wordMatrix M n).PosSemidef := by
  classical
  let hH := hM.1.1
  let U : Op I := hH.eigenvectorUnitary
  let d (i : I) : ℝ := hH.eigenvalues i
  let D (x : Fin n → I) : ℝ := ∏ t, d (x t)
  let V := wordMatrix U n
  have hu : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.property hH.eigenvectorUnitary)
  have hv : V * Vᴴ = 1 := by
    rw [show V = wordMatrix U n from rfl, ← wordMatrix_conjTranspose, ← wordMatrix_mul, hu, wordMatrix_one]
  have hd_nonneg (i : I) : 0 ≤ d i := hM.1.eigenvalues_nonneg i
  have hd_le (i : I) : d i ≤ 1 := by
    have htrace := hH.trace_eq_sum_eigenvalues
    rw [hM.2] at htrace
    have hsum : ∑ i, d i = 1 := by
      have h := congrArg Complex.re htrace
      simpa [Complex.re_sum, d] using h.symm
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hd_nonneg j) (Finset.mem_univ i)
  have hD_nonneg (x : Fin n → I) : 0 ≤ D x := Finset.prod_nonneg fun t _ => hd_nonneg (x t)
  have hD_le (x : Fin n → I) : D x ≤ 1 := Finset.prod_le_one (fun t _ => hd_nonneg (x t))
    (fun t _ => hd_le (x t))
  have hspec : wordMatrix M n = V * Matrix.diagonal (fun x => (D x : ℂ)) * Vᴴ := by
    have hspec : M = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := hH.spectral_theorem
    rw [hspec, wordMatrix_mul, wordMatrix_mul, wordMatrix_conjTranspose, wordMatrix_diagonal]
    simp only [D, Complex.ofReal_prod, V]
  rw [hspec]
  constructor
  · exact (Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr
      ⟨hD_nonneg i, by simp⟩)).mul_mul_conjTranspose_same V
  · have hd : (Matrix.diagonal (fun i => ((1 - D i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hD_le i), by simp⟩)
    have heq : (Matrix.diagonal (fun i => ((1 - D i : ℝ) : ℂ))) =
        (1 : Op (Fin n → I)) - Matrix.diagonal (fun i => (D i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have h := hd.mul_mul_conjTranspose_same V
    rwa [heq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hv] at h

private theorem bipCopies_psd_le_one {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (n : ℕ) :
    (bipCopies rho n).PosSemidef ∧
      ((1 : Op ((Fin n → A) × (Fin n → B))) - bipCopies rho n).PosSemidef := by
  classical
  let regroup : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun xy i => (xy.1 i, xy.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨hp, hp'⟩ := wordMatrix_psd_le_one rho h n
  refine ⟨hp.submatrix regroup, ?_⟩
  have heq : ((1 : Op (Fin n → A × B)) - wordMatrix rho n).submatrix regroup regroup =
      (1 : Op ((Fin n → A) × (Fin n → B))) - bipCopies rho n := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    rfl
  rw [← heq]
  convert hp'.submatrix regroup using 2
  ext x y
  simp only [Matrix.sub_apply, Matrix.one_apply]
  by_cases hxy : x = y <;> simp only [hxy, if_true, if_false]

end TensorPowers

section ProtocolCapacity

private theorem sum_kraus_conj_kronecker_one_le {X Y : Type} [Fintype X] [Fintype Y]
    {m kA l : ℕ} (a : Fin l → Fin kA → Matrix (Fin m) X ℂ)
    (kB : Fin l → ℕ) (b : (i : Fin l) → Fin (kB i) → Matrix (Fin m) Y ℂ)
    (ha : ∑ i, ∑ j, (a i j)ᴴ * a i j = 1) (hb : ∀ i, ∑ k, (b i k)ᴴ * b i k = 1)
    (T : Op (X × Y)) (hT : ((1 : Op (X × Y)) - T).PosSemidef) (hm : 0 < m) :
    eprFidelity (∑ i, ∑ j, ∑ k, (a i j ⊗ₖ b i k) * T * (a i j ⊗ₖ b i k)ᴴ) ≤
      ((Fintype.card X : ℝ) * Fintype.card Y) / m := by
  classical
  have hterm (i : Fin l) (j : Fin kA) (k : Fin (kB i)) :
      eprFidelity ((a i j ⊗ₖ b i k) * T * (a i j ⊗ₖ b i k)ᴴ) ≤
        (((a i j)ᴴ * a i j).trace.re * ((b i k)ᴴ * b i k).trace.re) / m := by
    let K := a i j ⊗ₖ b i k
    have hP := eprFidelity_nonneg _ (hT.mul_mul_conjTranspose_same K)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eprFidelity_sub] at hP
    have hstep : eprFidelity (K * T * Kᴴ) ≤ eprFidelity (K * Kᴴ) := sub_nonneg.mp hP
    refine hstep.trans ?_
    rw [show K * Kᴴ = (a i j * (a i j)ᴴ) ⊗ₖ (b i k * (b i k)ᴴ) by
      rw [show K = a i j ⊗ₖ b i k from rfl, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]]
    refine (eprFidelity_kronecker_le hm _ _ (Matrix.posSemidef_self_mul_conjTranspose _) 
      (Matrix.posSemidef_self_mul_conjTranspose _)).trans_eq ?_
    rw [Matrix.trace_mul_comm (a i j), Matrix.trace_mul_comm (b i k)]
  simp_rw [eprFidelity_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => hterm i j k).trans_eq ?_
  have ha' : (∑ i, ∑ j, ((a i j)ᴴ * a i j).trace.re) = Fintype.card X := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ha, Matrix.trace_one, Complex.natCast_re]
  have hb' (i : Fin l) : (∑ k, ((b i k)ᴴ * b i k).trace.re) = Fintype.card Y := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, hb i, Matrix.trace_one, Complex.natCast_re]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, hb', ← Finset.sum_mul, ha']

private theorem protocolFidelity_dim_bound {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (n : ℕ) (P : EntProtocol A B n)
    (hP : P.Valid) : eprFidelity (P.output rho) ≤
      ((((Fintype.card A : ℝ) * Fintype.card B) ^ n) / (P.m : ℝ)) := by
  obtain ⟨hm, ⟨_, ha⟩, hb⟩ := hP
  have hbound := sum_kraus_conj_kronecker_one_le P.alice.kraus (fun i => (P.bob i).k)
    (fun i => (P.bob i).kraus) ha (fun i => by
      have hbi := hb i
      unfold BobChannel.Valid IsKrausFamily at hbi
      rw [hbi])
    (bipCopies rho n) (by
      convert (bipCopies_psd_le_one rho h n).2 using 2
      ext x y
      simp only [Matrix.one_apply]
      by_cases hxy : x = y <;> simp only [hxy, if_true, if_false]) hm
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow] at hbound
  exact hbound

private theorem entAchieves_rate_le {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (r : ℝ) (P : (n : ℕ) → EntProtocol A B n)
    (hP : EntAchieves rho P r) : r ≤ Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card B) := by
  obtain ⟨hP, hf, hr⟩ := hP
  let d : ℝ := (Fintype.card A : ℝ) * Fintype.card B
  have hd : 0 < d := by have := Fintype.card_pos (α := A); have := Fintype.card_pos (α := B); positivity
  have hconv : Tendsto (fun n : ℕ => (Real.logb 2 d) + 1 / (n : ℝ)) atTop (nhds (Real.logb 2 d)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply le_of_tendsto_of_tendsto hr hconv
  filter_upwards [hf.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hn hn'
  have hm : 0 < ((P n).m : ℝ) := by exact_mod_cast (hP n).1
  have hnR : 0 < (n : ℝ) := by positivity
  have hdim : (1 / 2 : ℝ) ≤ d ^ n / ((P n).m : ℝ) :=
    hn.trans (protocolFidelity_dim_bound rho h n (P n) (hP n))
  have hle : ((P n).m : ℝ) ≤ 2 * (d ^ n) := by
    have := (le_div_iff₀ hm).mp hdim
    linarith
  have hlog := (Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) hm
    (mul_pos (by norm_num) (pow_pos hd _))).mpr hle
  rw [Real.logb_mul (by norm_num) (pow_ne_zero _ hd.ne'), Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
  change Real.logb 2 ((P n).m : ℝ) / (n : ℝ) ≤ _
  rw [div_le_iff₀ hnR]
  calc
    _ ≤ 1 + (n : ℝ) * Real.logb 2 d := hlog
    _ = _ := by field_simp; ring

private theorem entRates_bddAbove {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) :
    BddAbove {r | ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P r} := by
  refine ⟨Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card B), ?_⟩
  rintro r ⟨P, hP⟩
  exact entAchieves_rate_le rho h r P hP

end ProtocolCapacity

section DecouplingEstimate

private def gramEntry {A B E : Type} [Fintype B] (ψ : A × (B × E) → ℂ)
    (a a' : A) (e e' : E) : ℂ := ∑ b, ψ (a, b, e) * conj (ψ (a', b, e'))

private def hashedVector {A B E : Type} [Fintype A] {m : ℕ} (ψ : A × (B × E) → ℂ)
    (w : A → Fin m) (v : A → Fin 4) (z : Fin m × (B × E)) : ℂ :=
  ∑ a, (if w a = z.1 then phase (v a) else 0) * ψ (a, z.2)

private def referenceMarginal {A B E : Type} [Fintype A] [Fintype B] (ψ : A × (B × E) → ℂ) :
    Op E := fun e e' => ∑ a, gramEntry ψ a a e e'

private def decodeError {A B E : Type} [Fintype A] [Fintype B] {m : ℕ} (ψ : A × (B × E) → ℂ)
    (w : A → Fin m) (v : A → Fin 4) : Op (Fin m × E) := fun p q =>
  gramEntry (hashedVector ψ w v) p.1 q.1 p.2 q.2 -
    if p.1 = q.1 then (referenceMarginal ψ p.2 q.2) / (m : ℂ) else 0

private theorem decodeError_eq {A B E : Type} [Fintype A] [Fintype B] {m : ℕ}
    (ψ : A × (B × E) → ℂ) (w : A → Fin m) (v : A → Fin 4) (p q : Fin m × E) :
    decodeError ψ w v p q = ∑ a, ∑ b, branchCoeff p.1 q.1 a b w v * gramEntry ψ a b p.2 q.2 := by
  classical
  let L (x : Fin m) (a : A) : ℂ := if w a = x then phase (v a) else 0
  let G (a b : A) := gramEntry ψ a b p.2 q.2
  let U (a b : A) := L p.1 a * conj (L q.1 b) * G a b
  let V (a b : A) : ℂ := if a = b ∧ p.1 = q.1 then G a b / (m : ℂ) else 0
  have hmain : gramEntry (hashedVector ψ w v) p.1 q.1 p.2 q.2 = ∑ a, ∑ b, U a b := by
    change (∑ k : B, (∑ a : A, L p.1 a * ψ (a, k, p.2)) *
      conj (∑ b : A, L q.1 b * ψ (b, k, q.2))) = _
    let f (a b : A) (k : B) := (L p.1 a * ψ (a, k, p.2)) *
      conj (L q.1 b * ψ (b, k, q.2))
    calc
      _ = ∑ k : B, ∑ a : A, ∑ b : A, f a b k := by
        simp only [f, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = ∑ a : A, ∑ b : A, ∑ k : B, f a b k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp only [f, U, G, gramEntry]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]
        ring
  have hcenter : (if p.1 = q.1 then referenceMarginal ψ p.2 q.2 / (m : ℂ) else 0) =
      ∑ a, ∑ b, V a b := by
    have hv (a : A) : (∑ b, V a b) = if p.1 = q.1 then G a a / (m : ℂ) else 0 := by
      rw [Finset.sum_eq_single a]
      · simp [V]
      · intro b _ hb; simp [V, Ne.symm hb]
      · simp
    simp_rw [hv]
    by_cases hpq : p.1 = q.1 <;> simp [hpq, referenceMarginal, G, Finset.sum_div]
  unfold decodeError
  rw [hmain, hcenter, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst b
    by_cases hpq : p.1 = q.1
    · simp only [U, V, hpq, and_self, if_true, branchCoeff, branchWeight, branchChar_diag,
        one_mul, centeredColor, L]
      by_cases hw : w a = q.1
      · simp only [hw, if_true, phase_unit]
        ring
      · simp only [hw, if_false, map_zero, mul_zero, zero_mul]
        ring
    · by_cases hp : w a = p.1
      · have hq : w a ≠ q.1 := fun h => hpq (hp.symm.trans h)
        simp [U, V, hpq, hp, L, branchCoeff, branchWeight]
      · simp [U, V, hpq, hp, L, branchCoeff, branchWeight]
  · by_cases ha : w a = p.1 <;> by_cases hb : w b = q.1 <;>
      simp [U, V, hab, ha, hb, L, G, branchCoeff, branchWeight, branchChar]

private theorem branchCoeff_second_moment {A : Type} [Fintype A] {m : ℕ}
    (hm : 0 < m) (x y : Fin m) (g : A × A → ℂ) :
    coloredPhaseMean (fun w v => (Complex.normSq
      (∑ j : A × A, branchCoeff x y j.1 j.2 w v * g j) : ℂ)) =
    ∑ j : A × A, (if j.1 = j.2 then
        if x = y then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0
      else ((m : ℂ)⁻¹) ^ 2) * (Complex.normSq (g j) : ℂ) := by
  simp only [← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [coloredPhaseMean_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coloredPhaseMean_sum, Finset.sum_eq_single j]
  · rw [show (fun (w : A → Fin m) (v : A → Fin 4) => branchCoeff x y j.1 j.2 w v * g j *
        conj (branchCoeff x y j.1 j.2 w v * g j)) =
      (fun w v => (branchCoeff x y j.1 j.2 w v * conj (branchCoeff x y j.1 j.2 w v)) *
        (g j * conj (g j))) by funext w v; rw [map_mul]; ring,
      coloredPhaseMean_const_mul_right, branchCoeff_orthogonal hm]
    simp
  · intro k _ hkj
    rw [show (fun (w : A → Fin m) (v : A → Fin 4) => branchCoeff x y k.1 k.2 w v * g k *
        conj (branchCoeff x y j.1 j.2 w v * g j)) =
      (fun w v => (branchCoeff x y k.1 k.2 w v * conj (branchCoeff x y j.1 j.2 w v)) *
        (g k * conj (g j))) by funext w v; rw [map_mul]; ring,
      coloredPhaseMean_const_mul_right, branchCoeff_orthogonal hm]
    simp only [Prod.eta, if_neg hkj, zero_mul]
  · simp

private def diagonalErrorMass {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : ℝ :=
  ∑ a : A, ∑ e : E, ∑ f : E, Complex.normSq (gramEntry ψ a a e f)

private def gramMass {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : ℝ :=
  ∑ j : A × A, ∑ e : E, ∑ f : E, Complex.normSq (gramEntry ψ j.1 j.2 e f)

set_option maxHeartbeats 900000 in
private theorem averaged_decodeError {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {m : ℕ}
    (hm : 0 < m) (ψ : A × (B × E) → ℂ) :
    coloredPhaseMean (fun (w : A → Fin m) v =>
      ((∑ p : Fin m × E, ∑ q : Fin m × E,
          Complex.normSq (decodeError ψ w v p q)) : ℂ)) =
      ((gramMass ψ - (diagonalErrorMass ψ / m) : ℝ) : ℂ) := by
  classical
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  simp_rw [coloredPhaseMean_sum]
  have hterm (p q : Fin m × E) :
      coloredPhaseMean (fun (w : A → Fin m) v =>
        (Complex.normSq (decodeError ψ w v p q) : ℂ)) =
      ∑ j : A × A, (if j.1 = j.2 then
          if p.1 = q.1 then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0
        else ((m : ℂ)⁻¹) ^ 2) * (Complex.normSq (gramEntry ψ j.1 j.2 p.2 q.2) : ℂ) := by
    simpa only [Fintype.sum_prod_type, decodeError_eq] using
      branchCoeff_second_moment hm p.1 q.1 (fun j => gramEntry ψ j.1 j.2 p.2 q.2)
  simp_rw [hterm]
  let f (p q : Fin m × E) (j : A × A) : ℂ := (if j.1 = j.2 then
          if p.1 = q.1 then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0
        else ((m : ℂ)⁻¹) ^ 2) * (Complex.normSq (gramEntry ψ j.1 j.2 p.2 q.2) : ℂ)
  have hswap : (∑ p, ∑ q, ∑ j, f p q j) = ∑ j, ∑ p, ∑ q, f p q j := by
    calc
      _ = ∑ p, ∑ j, ∑ q, f p q j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  change (∑ p, ∑ q, ∑ j, f p q j) = _
  rw [hswap]
  have hscalar (j : A × A) : (∑ x : Fin m, ∑ y : Fin m, if j.1 = j.2 then
          if x = y then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0
        else ((m : ℂ)⁻¹) ^ 2) = 1 - if j.1 = j.2 then (m : ℂ)⁻¹ else 0 := by
    by_cases hj : j.1 = j.2
    · simp only [if_pos hj, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · simp only [if_neg hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_zero]
      field_simp
  let k (j : A × A) (x y : Fin m) := if j.1 = j.2 then
      if x = y then (m : ℂ)⁻¹ - ((m : ℂ)⁻¹) ^ 2 else 0 else ((m : ℂ)⁻¹) ^ 2
  let g (j : A × A) (e t : E) := (Complex.normSq (gramEntry ψ j.1 j.2 e t) : ℂ)
  have hpair (j : A × A) : (∑ p, ∑ q, f p q j) =
      (∑ e, ∑ t, g j e t) * (1 - if j.1 = j.2 then (m : ℂ)⁻¹ else 0) := by
    calc
      _ = ∑ x : Fin m, ∑ e : E, ∑ y : Fin m, ∑ t : E, k j x y * g j e t := by
        simp only [Fintype.sum_prod_type]
        rfl
      _ = ∑ x : Fin m, ∑ y : Fin m, k j x y * ∑ e : E, ∑ t : E, g j e t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Finset.mul_sum]
      _ = _ := by
        rw [mul_comm, ← hscalar j]
        simp only [Finset.sum_mul, k]
  simp only [hpair]
  let G (j : A × A) : ℂ := ∑ e, ∑ t, g j e t
  have diag (a : A) : (∑ b : A, if a = b then G (a, b) * (m : ℂ)⁻¹ else 0) =
      G (a, a) * (m : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  change (∑ j, G j * (1 - if j.1 = j.2 then (m : ℂ)⁻¹ else 0)) = _
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Fintype.sum_prod_type (f := fun j : A × A => if j.1 = j.2 then G j * (m : ℂ)⁻¹ else 0)]
  simp only [diag, ← Finset.sum_mul]
  unfold gramMass diagonalErrorMass
  push_cast
  rfl


private theorem gramMass_swap {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) :
    gramMass ψ = ∑ b : B, ∑ c : B,
      Complex.normSq (∑ a : A, ∑ e : E, conj (ψ (a, b, e)) * ψ (a, c, e)) := by
  let S (b c : B) (x : A × E) (y : A × E) : ℂ :=
    (ψ (x.1, b, x.2) * conj (ψ (y.1, b, y.2))) *
      (conj (ψ (x.1, c, x.2)) * ψ (y.1, c, y.2))
  have hprodL (x y : A × E) :
      (Complex.normSq (gramEntry ψ x.1 y.1 x.2 y.2) : ℂ) = ∑ b, ∑ c, S b c x y := by
    rw [← Complex.mul_conj]
    simp only [gramEntry, map_sum, map_mul, Complex.conj_conj, S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hprodR (b c : B) :
      (Complex.normSq (∑ a, ∑ e, conj (ψ (a, b, e)) * ψ (a, c, e)) : ℂ) =
        ∑ y, ∑ x, S b c x y := by
    rw [← Complex.mul_conj, ← Fintype.sum_prod_type (f := fun x : A × E =>
      conj (ψ (x.1, b, x.2)) * ψ (x.1, c, x.2))]
    simp only [map_sum, map_mul, Complex.conj_conj, S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  apply Complex.ofReal_injective
  unfold gramMass
  simp only [Complex.ofReal_sum, Fintype.sum_prod_type (f := fun j : A × A =>
    ∑ e : E, ∑ f : E, (Complex.normSq (gramEntry ψ j.1 j.2 e f) : ℂ))]
  calc
    _ = ∑ y : A × E, ∑ x : A × E, (Complex.normSq (gramEntry ψ x.1 y.1 x.2 y.2) : ℂ) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      let f (b : A) (e t : E) : ℂ := (Complex.normSq (gramEntry ψ b a e t) : ℂ)
      calc
        _ = ∑ b : A, ∑ t : E, ∑ e : E, f b e t := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ y, ∑ x, S b c x y := by
      simp only [hprodL]
      calc
        _ = ∑ yz : (A × E) × (A × E), ∑ bc : B × B, S bc.1 bc.2 yz.2 yz.1 := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ bc : B × B, ∑ yz : (A × E) × (A × E), S bc.1 bc.2 yz.2 yz.1 := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    _ = _ := by simp only [hprodR]

end DecouplingEstimate

section Fidelity

private theorem eprFidelity_le_trace {m : ℕ} (M : Op (Fin m × Fin m)) (hM : M.PosSemidef) :
    eprFidelity M ≤ M.trace.re := by
  classical
  by_cases hm : m = 0
  · subst m; simp [eprFidelity, Matrix.trace]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let C : Op (Fin m × Fin m) := (M.trace.re : ℂ) • 1
  have hc : (C - M).PosSemidef := by
    convert trace_smul_one_sub_psd M hM using 2
    ext x y
    simp only [C, Matrix.smul_apply, Matrix.one_apply]
    by_cases hxy : x = y <;> simp only [hxy, if_true, if_false]
  have hf := eprFidelity_nonneg _ hc
  rw [eprFidelity_sub, sub_nonneg] at hf
  refine hf.trans_eq ?_
  let β (x : Fin m × Fin m) := bell (Fin m) x
  have hb (i : Fin m) : β (i, i) = (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) := by simp [β, bell]
  have hz (i j : Fin m) (hij : i ≠ j) : β (i, j) = 0 := by simp [β, bell, hij]
  unfold eprFidelity
  change (∑ x, ∑ y, conj (β x) * C x y * β y).re = _
  have hd (x : Fin m × Fin m) : (∑ y, conj (β x) * C x y * β y) =
      (M.trace.re : ℂ) * (Complex.normSq (β x) : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp only [C, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← Complex.mul_conj]
      ring
    · intro y _ hy
      simp [C, Matrix.one_apply_ne (Ne.symm hy)]
    · simp
  rw [show (∑ x, ∑ y, conj (β x) * C x y * β y) =
      ∑ x, (M.trace.re : ℂ) * (Complex.normSq (β x) : ℂ) from Finset.sum_congr rfl fun x _ => hd x]
  rw [← Finset.mul_sum]
  have hn : (∑ x, (Complex.normSq (β x) : ℂ)) = 1 := by
    rw [Fintype.sum_prod_type]
    have hsum (i : Fin m) : (∑ j, (Complex.normSq (β (i, j)) : ℂ)) = ((m : ℂ)⁻¹) := by
      rw [Finset.sum_eq_single i]
      · rw [hb, Complex.normSq_ofReal, ← mul_inv, ← sq, Real.sq_sqrt hm'.le]
        push_cast
        rfl
      · intro j _ hj; simp [hz i j (Ne.symm hj)]
      · simp
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hm)
  simp [hn]

private theorem kraus_branch_trace {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    {l k : ℕ} (a : Fin l → Fin k → Matrix Z X ℂ) (K : Fin l → Type) [∀ i, Fintype (K i)]
    (b : (i : Fin l) → K i → Matrix W Y ℂ)
    (ha : ∑ i, ∑ j, (a i j)ᴴ * a i j = 1) (hb : ∀ i, ∑ j, (b i j)ᴴ * b i j = 1)
    (T : Op (X × Y)) :
    (∑ i, ∑ j, ∑ t, (a i j ⊗ₖ b i t) * T * (a i j ⊗ₖ b i t)ᴴ).trace = T.trace := by
  classical
  let L (i : Fin l) (j : Fin k) (t : K i) := a i j ⊗ₖ b i t
  have hk (i : Fin l) (j : Fin k) (t : K i) :
      (L i j t * T * (L i j t)ᴴ).trace = ((L i j t)ᴴ * L i j t * T).trace :=
    Matrix.trace_mul_cycle _ _ _
  change (∑ i, ∑ j, ∑ t, L i j t * T * (L i j t)ᴴ).trace = _
  simp only [Matrix.trace_sum, hk]
  simp_rw [← Matrix.trace_sum, ← Matrix.sum_mul]
  have h := fun (i : Fin l) (j : Fin k) (t : K i) =>
    (Matrix.mul_kronecker_mul ((a i j)ᴴ) (a i j) ((b i t)ᴴ) (b i t)).symm
  simp only [L, Matrix.conjTranspose_kronecker, h]
  have hl (i : Fin l) (j : Fin k) :
      (∑ t, ((a i j)ᴴ * a i j) ⊗ₖ ((b i t)ᴴ * b i t)) = ((a i j)ᴴ * a i j) ⊗ₖ 1 := by
    rw [← hb i]
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  simp only [hl]
  have hr : (∑ i, ∑ j, ((a i j)ᴴ * a i j) ⊗ₖ (1 : Op Y)) = (1 : Op X) ⊗ₖ (1 : Op Y) := by
    rw [← ha]
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hr, Matrix.one_kronecker_one, Matrix.one_mul]

private theorem protocolFidelity_le_one {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (n : ℕ) (P : EntProtocol A B n)
    (hP : P.Valid) : eprFidelity (P.output rho) ≤ 1 := by
  have hp : (P.output rho).PosSemidef := by
    unfold EntProtocol.output
    iterate 3 apply Matrix.posSemidef_sum _ (fun _ _ => ?_)
    exact (bipCopies_psd_le_one rho h n).1.mul_mul_conjTranspose_same _
  refine (eprFidelity_le_trace _ hp).trans_eq ?_
  have htrace := kraus_branch_trace P.alice.kraus (fun i => Fin (P.bob i).k)
    (fun i => (P.bob i).kraus) hP.2.1.2 (fun i => by
      have hbi := hP.2.2 i
      unfold BobChannel.Valid IsKrausFamily at hbi
      rw [hbi]) (bipCopies rho n)
  change (P.output rho).trace = (bipCopies rho n).trace at htrace
  rw [htrace, bipCopies_trace, h.2, one_pow, Complex.one_re]

end Fidelity

section Purification

private theorem traceLeft_psd {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) (hρ : ρ.PosSemidef) : (QAlgorithms.traceLeft ρ).PosSemidef := by
  have hh (a : A) := hρ.submatrix (fun b : B => (a,b))
  have heq : QAlgorithms.traceLeft ρ = ∑ a : A, ρ.submatrix (fun b : B => (a,b)) (fun b : B => (a,b)) := by
    ext x y; simp only [QAlgorithms.traceLeft, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun _ _ => hh _

private theorem traceLeft_trace {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) : (QAlgorithms.traceLeft ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, QAlgorithms.traceLeft, Matrix.of_apply]
  exact Finset.sum_comm

private theorem frobNorm_sq_eq {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) :
    QAlgorithms.frobNorm M ^ 2 = ∑ x, ∑ y, Complex.normSq (M x y) := by
  let v : EuclideanSpace ℂ (X × Y) := WithLp.toLp 2 (fun p => M p.1 p.2)
  have h : QAlgorithms.frobNorm M = ‖v‖ := by
    open scoped Matrix.Norms.Frobenius in
    change ‖M‖ = ‖v‖
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]
    norm_num [v, Real.rpow_two]
  rw [h, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [v, Complex.sq_norm]

private theorem traceNorm_dimension_bound {J : Type} [Fintype J] [DecidableEq J] (M : Op J) :
    QAlgorithms.traceNorm M ≤ Real.sqrt ((Fintype.card J : ℝ) * ∑ x, ∑ y, Complex.normSq (M x y)) := by
  classical
  have h := QAlgorithms.Papers.Independent.Intake100.P01.trace_norm_hilbert_schmidt M
  rw [frobNorm_sq_eq] at h
  have hrank : (M.rank : ℝ) ≤ Fintype.card J := by exact_mod_cast Matrix.rank_le_card_width M
  have hn : (0 : ℝ) ≤ ∑ x, ∑ y, Complex.normSq (M x y) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_right hrank hn))

private theorem approx_overlap {J R : Type} [Fintype J] [Fintype R] [Nonempty J] [Nonempty R]
    (σ τ : Op J) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    [DecidableEq J] [DecidableEq R]
    (ψ φ : J × R → ℂ)
    (hψ : QAlgorithms.Papers.Independent.Claimed50.P12.UnnormalizedPurifies ψ σ)
    (hφ : QAlgorithms.Papers.Independent.Claimed50.P12.UnnormalizedPurifies φ τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Matrix.unitaryGroup R ℂ,
      (σ.trace.re + τ.trace.re) / 2 - QAlgorithms.traceNorm (σ - τ) / 2 - ε <
        ‖∑ x : J × R, conj (ψ x) * ∑ r : R, (U : Op R) x.2 r * φ (x.1, r)‖ := by
  have hlo := QAlgorithms.Papers.Independent.Advance50.P05.positiveOperatorFidelityLowerBound σ τ hσ hτ
  have hup := QAlgorithms.Papers.Independent.Claimed50.P12.lemmaB_3 σ τ hσ hτ ψ φ hψ hφ
  let S := {z : ℝ | ∃ U : Matrix.unitaryGroup R ℂ, z =
    ‖∑ x : J × R, conj (ψ x) * ∑ r : R, (U : Op R) x.2 r * φ (x.1, r)‖}
  have hne : S.Nonempty := ⟨_, 1, rfl⟩
  have hlt : (σ.trace.re + τ.trace.re) / 2 - QAlgorithms.traceNorm (σ - τ) / 2 - ε < sSup S := by
    rw [← hup]
    linarith
  obtain ⟨z, ⟨U, rfl⟩, hz⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨U, hz⟩

end Purification

section DecouplingProtocol

private def branchKraus {A : Type} [Fintype A] {m : ℕ}
    (w : A → Fin m) (v : A → Fin 4) : Matrix (Fin m) A ℂ :=
  fun x a => if w a = x then phase (v a) / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ) else 0

private theorem branchKraus_complete {A : Type} [Fintype A] {m : ℕ}
    (w : A → Fin m) : (∑ v : A → Fin 4, (branchKraus w v)ᴴ * branchKraus w v) = 1 := by
  classical
  let h : ℕ := Fintype.card A
  let scale := (Real.sqrt ((4 : ℝ) ^ h) : ℂ)
  have hscaleC : conj scale = scale := Complex.conj_ofReal _
  have sqscale : scale * scale = (4 : ℂ) ^ h := by
    have hp : (0 : ℝ) ≤ (4 : ℝ) ^ h := by positivity
    change ((Real.sqrt ((4 : ℝ) ^ h) : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hp, Complex.ofReal_pow]
    norm_num
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hinner (v : A → Fin 4) :
      (∑ x, conj (branchKraus w v x a) * branchKraus w v x b) =
        if w a = w b then (phase (v b) * conj (phase (v a))) / (4 : ℂ) ^ h else 0 := by
    rw [Finset.sum_eq_single (w a)]
    · by_cases hw : w a = w b
      · simp only [branchKraus, if_true, hw, map_div₀]
        change conj (phase (v a)) / conj scale * (phase (v b) / scale) = _
        rw [hscaleC, div_mul_div_comm, sqscale, mul_comm (conj (phase (v a)))]
      · simp [branchKraus, hw, Ne.symm hw]
    · intro x _ hx
      simp [branchKraus, Ne.symm hx]
    · simp
  simp_rw [show ∀ (v : A → Fin 4) (x : Fin m), star (branchKraus w v x a) =
    conj (branchKraus w v x a) from fun _ _ => rfl, hinner]
  by_cases hw : w a = w b
  · simpa [hw, ← Finset.sum_div, phaseMean, h, Matrix.one_apply, eq_comm] using phaseMean_pair b a
  · have hab : a ≠ b := fun e => hw (congrArg w e)
    simp [hw, hab]

private def coloredPhaseError {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {m : ℕ}
    (ψ : A × (B × E) → ℂ) (w : A → Fin m) (v : A → Fin 4) : ℝ :=
  ∑ p : Fin m × E, ∑ q : Fin m × E, Complex.normSq (decodeError ψ w v p q)

private theorem exists_color_error_le {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {m : ℕ}
    (hm : 0 < m) (ψ : A × (B × E) → ℂ) :
    ∃ w : A → Fin m, (∑ v : A → Fin 4, coloredPhaseError ψ w v) / (4 : ℝ) ^ Fintype.card A ≤
      gramMass ψ := by
  classical
  let R : ℝ := gramMass ψ - diagonalErrorMass ψ / m
  let f (w : A → Fin m) : ℝ := (∑ v : A → Fin 4, coloredPhaseError ψ w v) / (4 : ℝ) ^ Fintype.card A
  have h : colorMean (fun w => (f w : ℂ)) = (R : ℂ) := by
    have h' := averaged_decodeError hm ψ
    unfold coloredPhaseMean at h'
    convert h' using 2
    funext w
    unfold f phaseMean coloredPhaseError
    push_cast
    rfl
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hC : (m : ℂ) ^ Fintype.card A ≠ 0 := by positivity
  have hsumC := (div_eq_iff hC).mp h
  have hsum : (∑ w, f w) = R * (m : ℝ) ^ Fintype.card A := by
    norm_cast at hsumC ⊢
    simpa only [← Complex.ofReal_sum, Complex.ofReal_inj] using hsumC
  have hsum' : (∑ w : A → Fin m, f w) ≤ ∑ _ : A → Fin m, R := by
    rw [hsum]
    simp [nsmul_eq_mul, Nat.cast_pow, mul_comm]
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum'
  refine ⟨w, hw.trans ?_⟩
  unfold R
  exact sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by positivity))

private theorem exists_color_trace_error_le {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {m : ℕ}
    (hm : 0 < m) (ψ : A × (B × E) → ℂ) :
    ∃ w : A → Fin m, (∑ v : A → Fin 4, QAlgorithms.traceNorm (decodeError ψ w v)) /
      (4 : ℝ) ^ Fintype.card A ≤ Real.sqrt ((m : ℝ) * Fintype.card E * gramMass ψ) := by
  obtain ⟨w, hw⟩ := exists_color_error_le hm ψ
  refine ⟨w, ?_⟩
  let t (v : A → Fin 4) := coloredPhaseError ψ w v
  let D : ℝ := (m : ℝ) * Fintype.card E
  let card : ℝ := (4 : ℝ) ^ Fintype.card A
  have hc : 0 < card := by unfold card; positivity
  have hcount : (Fintype.card (A → Fin 4) : ℝ) = card := by simp [card, Nat.cast_pow]
  have h0 (v : A → Fin 4) : 0 ≤ t v := by
    unfold t coloredPhaseError
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have htrace (v : A → Fin 4) : QAlgorithms.traceNorm (decodeError ψ w v) ≤ Real.sqrt (D * t v) := by
    simpa [Fintype.card_prod, Nat.cast_mul, D, t, coloredPhaseError] using
      traceNorm_dimension_bound (decodeError ψ w v)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => htrace v) hc.le).trans ?_
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc)]
  have hD : 0 ≤ D := by unfold D; positivity
  have hb (v : A → Fin 4) : (Real.sqrt (D * t v)) ^ 2 = D * t v := Real.sq_sqrt (mul_nonneg hD (h0 v))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : A → Fin 4 => 1)
    (fun v => Real.sqrt (D * t v))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcount, hb,
    ← Finset.mul_sum] at hcs
  have hsum : (∑ v, t v) ≤ gramMass ψ * card := (div_le_iff₀ hc).mp hw
  calc
    _ ≤ card * (D * ∑ v, t v) := hcs
    _ ≤ card * (D * (gramMass ψ * card)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum hD) hc.le
    _ = _ := by ring

end DecouplingProtocol

section Typicality

open QAlgorithms (vnEntropy)

private def spectralLaw {J : Type} [Fintype J] (M : Op J) (h : IsDensityMatrix M) : WildeQIT.FinDist J where
  prob := h.1.1.eigenvalues
  nonneg := h.1.eigenvalues_nonneg
  sum_eq_one := by
    have hw := h.2.symm.trans h.1.1.trace_eq_sum_eigenvalues
    have hr := congrArg Complex.re hw
    simpa [Complex.re_sum] using hr.symm

private theorem spectralLaw_entropy {J : Type} [Fintype J] [DecidableEq J] (M : Op J) (h : IsDensityMatrix M) :
    WildeQIT.entropy (spectralLaw M h) = vnEntropy M := by
  exact (vnEntropy_eigenvalues M h.1.1).symm

private theorem typical_probability_upper {J : Type} [Fintype J] (p : WildeQIT.FinDist J)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} {x : Fin n → J} (h : x ∈ WildeQIT.typicalSet p n δ) :
    (p.iid n).prob x ≤ (2 : ℝ) ^ ((n : ℝ) * (-WildeQIT.entropy p + δ)) := by
  obtain ⟨hx, hdev⟩ := WildeQIT.mem_typicalSet.mp h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow := (abs_le.mp hdev).1
  unfold WildeQIT.sampleEntropy at hlow
  apply (Real.logb_le_iff_le_rpow (by norm_num) hx).mp
  have heq : -(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x) =
      -Real.logb 2 ((p.iid n).prob x) / (n : ℝ) := by ring
  rw [heq, le_sub_iff_add_le, le_div_iff₀ hnR] at hlow
  linarith

private theorem typical_probability_lower {J : Type} [Fintype J] (p : WildeQIT.FinDist J)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} {x : Fin n → J} (h : x ∈ WildeQIT.typicalSet p n δ) :
    (2 : ℝ) ^ (-(n : ℝ) * (WildeQIT.entropy p + δ)) ≤ (p.iid n).prob x := by
  obtain ⟨hx, hdev⟩ := WildeQIT.mem_typicalSet.mp h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hhigh := (abs_le.mp hdev).2
  unfold WildeQIT.sampleEntropy at hhigh
  apply (Real.le_logb_iff_rpow_le (by norm_num) hx).mp
  have heq : -(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x) =
      -Real.logb 2 ((p.iid n).prob x) / (n : ℝ) := by ring
  rw [heq, sub_le_iff_le_add, div_le_iff₀ hnR] at hhigh
  linarith

private theorem typical_card_upper {J : Type} [Fintype J] (p : WildeQIT.FinDist J)
    {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ((WildeQIT.typicalSet p n δ).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (WildeQIT.entropy p + δ)) := by
  classical
  let S := WildeQIT.typicalSet p n δ
  let x := (n : ℝ) * (WildeQIT.entropy p + δ)
  have h0 : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  have hsum : (∑ i ∈ S, (p.iid n).prob i) ≤ 1 := by
    rw [← (p.iid n).sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (p.iid n).nonneg i)
  have hbound : (S.card : ℝ) * ((2 : ℝ) ^ x)⁻¹ ≤ 1 := by
    refine le_trans ?_ hsum
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => by
      change ((2 : ℝ) ^ x)⁻¹ ≤ (p.iid n).prob i
      rw [← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      exact (by simpa only [x, neg_mul] using typical_probability_lower p hn hi)
  have hh := (div_le_iff₀ h0).mp (show (S.card : ℝ) / (2 : ℝ) ^ x ≤ 1 by rwa [div_eq_mul_inv])
  simpa [S, x] using hh

private theorem typicalProjector_diag_eq {J : Type} [Fintype J] (U : Op J)
    (p : WildeQIT.FinDist J) (n : ℕ) (δ : ℝ) :
    WildeQIT.Schumacher.typicalProjector U p n δ =
      let V := WildeQIT.Schumacher.tensorPow n U
      V * Matrix.diagonal (fun x => if x ∈ WildeQIT.typicalSet p n δ then (1 : ℂ) else 0) * Vᴴ := by
  classical
  ext x y
  simp only [WildeQIT.Schumacher.typicalProjector, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply (N := (WildeQIT.Schumacher.tensorPow n U)ᴴ)]
  simp only [Matrix.mul_diagonal, WildeQIT.Schumacher.tensorPow, Matrix.of_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

end Typicality

section BobRecovery

private def vectorMass {J : Type} [Fintype J] (ψ : J → ℂ) : ℝ := ∑ j, Complex.normSq (ψ j)

private def gramMatrix {X Y : Type} [Fintype Y] (ψ : X × Y → ℂ) : Op X :=
  fun x x' => ∑ y, ψ (x, y) * conj (ψ (x', y))

private theorem gramMatrix_psd {X Y : Type} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ) :
    (gramMatrix ψ).PosSemidef := by
  let C : Matrix X Y ℂ := fun x y => ψ (x, y)
  classical
  have heq : gramMatrix ψ = C * Cᴴ := rfl
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose C

private theorem gramMatrix_trace {X Y : Type} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ) :
    (gramMatrix ψ).trace.re = vectorMass ψ := by
  simp [Matrix.trace, gramMatrix, vectorMass, Fintype.sum_prod_type, Complex.mul_conj, Complex.re_sum]

private theorem purifies_gramMatrix {X Y : Type} [Fintype Y] (ψ : X × Y → ℂ) :
    QAlgorithms.Papers.Independent.Claimed50.P12.UnnormalizedPurifies ψ (gramMatrix ψ) := rfl

private theorem overlap_normSq_le {J : Type} [Fintype J] (f g : J → ℂ) :
    Complex.normSq (∑ j, conj (f j) * g j) ≤ vectorMass f * vectorMass g := by
  rw [Complex.normSq_eq_norm_sq]
  have hn : ‖∑ j, conj (f j) * g j‖ ≤ ∑ j, ‖f j‖ * ‖g j‖ := by
    simpa only [norm_mul, Complex.norm_conj] using norm_sum_le (s := Finset.univ) (f := fun j => conj (f j) * g j)
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  simpa only [vectorMass, Complex.sq_norm] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖f j‖) (fun j => ‖g j‖)

private def embedBob {m : ℕ} (hm : 0 < m) (B E : Type) [Nonempty E] (b : B) : Fin m × (E × B) :=
  (⟨0, hm⟩, Classical.choice inferInstance, b)

private def embedBobMatrix {m : ℕ} (hm : 0 < m) (B E : Type) [Nonempty E] :
    Matrix (Fin m × (E × B)) B ℂ :=
  fun z b => if z = embedBob hm B E b then 1 else 0

private theorem embedBobMatrix_isometry {m : ℕ} (hm : 0 < m) (B E : Type)
    [Fintype B] [Fintype E] [Nonempty E] :
    (embedBobMatrix hm B E)ᴴ * embedBobMatrix hm B E = 1 := by
  classical
  ext b c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedBobMatrix]
  rw [Finset.sum_eq_single (embedBob hm B E b)]
  · by_cases h : b = c
    · subst c; simp
    · have he : embedBob hm B E b ≠ embedBob hm B E c := fun e => h (congrArg (fun z => z.2.2) e)
      simp [he, h]
  · intro z _ hz
    simp [hz]
  · simp

private def recoveryKraus {m : ℕ} {B R : Type} [Fintype R]
    (V : Matrix (Fin m × R) B ℂ) (r : R) : Matrix (Fin m) B ℂ := fun c b => V (c, r) b

private theorem recoveryKraus_complete {m : ℕ} {B R : Type} [Fintype R]
    (V : Matrix (Fin m × R) B ℂ) (hV : Vᴴ * V = 1) :
    ∑ r, (recoveryKraus V r)ᴴ * recoveryKraus V r = 1 := by
  classical
  ext b c
  rw [← hV]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, recoveryKraus]
  exact Finset.sum_comm

end BobRecovery

section UhlmannRecovery

private def entTargetVector {m : ℕ} {B E : Type} [Fintype E] [Nonempty B]
    (τ : Op E) (z : (Fin m × E) × (Fin m × (E × B))) : ℂ :=
  bell (Fin m) (z.1.1, z.2.1) * (if z.2.2.2 = Classical.choice (inferInstance : Nonempty B) then
    CFC.sqrt τ z.1.2 z.2.2.1 else 0)

private theorem entTarget_gram {m : ℕ} (hm : 0 < m) {B E : Type} [Fintype E] [Fintype B]
    [Nonempty B] (τ : Op E) (hτ : τ.PosSemidef) (p q : Fin m × E) :
    gramMatrix (entTargetVector (B := B) (m := m) τ) p q =
      if p.1 = q.1 then τ p.2 q.2 / (m : ℂ) else 0 := by
  classical
  let d : ℂ := ((Real.sqrt (m : ℝ))⁻¹ : ℝ)
  have hd : d * conj d = (m : ℂ)⁻¹ := by
    have hmR : (0 : ℝ) ≤ m := by positivity
    change (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) * _ = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt hmR]
    push_cast
    rfl
  let C := CFC.sqrt τ
  have hC : C * Cᴴ = τ := by
    have hc : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
    rw [show Cᴴ = C from hc.1]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hτ)
  let b₀ : B := Classical.choice inferInstance
  simp only [gramMatrix, Fintype.sum_prod_type]
  have hb (x y : Fin m) : bell (Fin m) (x, y) = if x = y then d else 0 := by simp [bell, d]
  have hinner (x : Fin m) (e : E) : (∑ b : B,
      entTargetVector τ (p, x, e, b) * conj (entTargetVector τ (q, x, e, b))) =
      (if p.1 = x then d else 0) * C p.2 e * conj ((if q.1 = x then d else 0) * C q.2 e) := by
    rw [Finset.sum_eq_single b₀]
    · simp [entTargetVector, hb, b₀, C]
    · intro b _ hb'; simp [entTargetVector, b₀, hb']
    · simp
  simp only [hinner]
  rw [Finset.sum_eq_single p.1]
  · by_cases hpq : p.1 = q.1
    · have hsum : (∑ e, C p.2 e * conj (C q.2 e)) = τ p.2 q.2 := congrFun (congrFun hC p.2) q.2
      simp only [if_true, hpq, map_mul]
      calc
        _ = ∑ e, (d * conj d) * (C p.2 e * conj (C q.2 e)) := by
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← Finset.mul_sum, hsum, hd, div_eq_mul_inv, mul_comm]
    · simp [hpq, Ne.symm hpq]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private def embeddedVector {m : ℕ} (hm : 0 < m) {B E : Type} [Fintype B] [Fintype E]
    [Nonempty E] (ψ : Fin m × (B × E) → ℂ) : (Fin m × E) × (Fin m × (E × B)) → ℂ :=
  fun z => ∑ b : B, embedBobMatrix hm B E z.2 b * ψ (z.1.1, b, z.1.2)

private theorem embeddedVector_gram {m : ℕ} (hm : 0 < m) {B E : Type} [Fintype B] [Fintype E]
    [Nonempty E] (ψ : Fin m × (B × E) → ℂ) (p q : Fin m × E) :
    gramMatrix (embeddedVector hm ψ) p q = gramEntry ψ p.1 q.1 p.2 q.2 := by
  classical
  let M : Matrix (Fin m × (E × B)) B ℂ := embedBobMatrix hm B E
  let f (p : Fin m × E) (b : B) := ψ (p.1, b, p.2)
  have hM : Mᴴ * M = 1 := embedBobMatrix_isometry hm B E
  have sum_expand : gramMatrix (embeddedVector hm ψ) p q =
      ∑ r, ∑ b : B, ∑ c : B,
        (conj (M r c) * M r b) * (f p b * conj (f q c)) := by
    simp only [gramMatrix, embeddedVector, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      change (M r b * f p b) * (conj (M r c) * conj (f q c)) = _
      ring
  rw [sum_expand, Finset.sum_comm]
  have hinner (b c : B) : (∑ r, conj (M r c) * M r b) = if c = b then 1 else 0 := by
    have h := congrFun (congrFun hM c) b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using h
  unfold gramEntry
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end UhlmannRecovery

section SmoothingBounds

private theorem typical_block_properties {J : Type} [Fintype J] (M : Op J) (h : IsDensityMatrix M)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (1 - ε : ℝ) ≤ ∑ x ∈ WildeQIT.typicalSet (spectralLaw M h) n δ,
      ((spectralLaw M h).iid n).prob x := by
  classical
  let p := spectralLaw M h
  let U : Op J := h.1.1.eigenvectorUnitary
  have hSpec : WildeQIT.Schumacher.IsSpectralDecomposition M U p :=
    ⟨Subtype.property h.1.1.eigenvectorUnitary, h.1.1.spectral_theorem⟩
  obtain ⟨N, hN⟩ := WildeQIT.Schumacher.property_15_1_1 M U p hSpec ε hε hε1 δ hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  specialize hN n hn
  let V := wordMatrix U n
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (Subtype.property h.1.1.eigenvectorUnitary)
  have hV : Vᴴ * V = 1 := by
    change (wordMatrix U n)ᴴ * wordMatrix U n = _
    rw [← wordMatrix_conjTranspose, ← wordMatrix_mul, hU, wordMatrix_one]
  let i (x : Fin n → J) : ℂ := if x ∈ WildeQIT.typicalSet p n δ then 1 else 0
  let q (x : Fin n → J) : ℂ := ((p.iid n).prob x : ℝ)
  have hproj : WildeQIT.Schumacher.typicalProjector U p n δ = V * Matrix.diagonal i * Vᴴ :=
    typicalProjector_diag_eq U p n δ
  have hpow : WildeQIT.Schumacher.tensorPow n M = V * Matrix.diagonal q * Vᴴ := by
    change wordMatrix M n = _
    have e : M = U * Matrix.diagonal (fun j => (p.prob j : ℂ)) * Uᴴ := hSpec.2
    rw [e, wordMatrix_mul, wordMatrix_mul, wordMatrix_conjTranspose, wordMatrix_diagonal]
    simp only [q, V, WildeQIT.FinDist.iid_prob, Complex.ofReal_prod]
  have htrace : (WildeQIT.Schumacher.typicalProjector U p n δ *
      WildeQIT.Schumacher.tensorPow n M).trace.re = ∑ x ∈ WildeQIT.typicalSet p n δ, ((p.iid n).prob x) := by
    rw [hproj, hpow]
    have hprod : (V * Matrix.diagonal i * Vᴴ) * (V * Matrix.diagonal q * Vᴴ) =
        V * (Matrix.diagonal i * Matrix.diagonal q) * Vᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [i, q, ite_mul, one_mul, zero_mul, Complex.re_sum, apply_ite,
      Complex.ofReal_re, Complex.zero_re]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  exact htrace ▸ hN

end SmoothingBounds

section AsymptoticAssembly

private def targetDimension (r : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊r * (n : ℝ)⌋₊

private theorem targetDimension_pos (r : ℝ) (n : ℕ) : 0 < targetDimension r n := by
  unfold targetDimension
  positivity

private theorem targetDimension_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (targetDimension r n : ℝ) ≤ (2 : ℝ) ^ (r * (n : ℝ)) := by
  unfold targetDimension
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

private theorem typical_exponential_decay {r HB HE δ : ℝ} (hr : 0 ≤ r) (h : r + 2 * δ < HB - HE) :
    Tendsto (fun n : ℕ => Real.sqrt ((targetDimension r n : ℝ) *
      (2 : ℝ) ^ ((n : ℝ) * (HE + δ)) * (2 : ℝ) ^ ((n : ℝ) * (-HB + δ)))) atTop (nhds 0) := by
  let gap := r + 2 * δ - HB + HE
  have hg : gap < 0 := by dsimp [gap]; linarith
  have hb0 : 0 ≤ (2 : ℝ) ^ gap := by positivity
  have hb1 : (2 : ℝ) ^ gap < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2 : ℝ)) hg
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).sqrt
  simp only [Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt ?_)
  calc
    _ ≤ (2 : ℝ) ^ (r * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (HE + δ)) *
          (2 : ℝ) ^ ((n : ℝ) * (-HB + δ)) := by
      gcongr
      exact targetDimension_le r hr n
    _ = ((2 : ℝ) ^ gap) ^ n := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)), ← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
        ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      dsimp [gap]
      ring

private theorem rate_of_fidelity_approximation {A B : Type} [Fintype A] [Fintype B]
    (rho : Op (A × B)) (h : IsDensityMatrix rho) (r : ℝ) (hr : 0 ≤ r)
    (build : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
      ∃ P : EntProtocol A B n, P.Valid ∧ P.m = targetDimension r n ∧
        1 - e ≤ eprFidelity (P.output rho)) :
    ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P r := by
  refine entailsAchieves_of_eventual_protocols rho r fun ε hε => ?_
  have hlim : Tendsto (fun n : ℕ => Real.logb 2 (targetDimension r n : ℝ) / (n : ℝ)) atTop (nhds r) :=
    rate_pow_floor hr
  filter_upwards [build (ε / 3) (by positivity), (Metric.tendsto_nhds.mp hlim) (ε / 3) (by positivity)]
    with n hbuild hn
  obtain ⟨P, hP, hdim, hfid⟩ := hbuild
  have hup := protocolFidelity_le_one rho h n P hP
  have hrate : |Real.logb 2 (P.m : ℝ) / (n : ℝ) - r| < ε / 3 := by
    rw [hdim]
    simpa only [Real.dist_eq] using hn
  refine ⟨P, hP, ?_⟩
  unfold protocolError
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith

private theorem hashingInequality_of_rates {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (rho : Op (A × B)) (h : IsDensityMatrix rho)
    (achievable : ∀ r : ℝ, 0 ≤ r → r < coherentInfo rho →
      ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P r) :
    coherentInfo rho ≤ entCapacity rho := by
  by_cases hc : coherentInfo rho ≤ 0
  · exact hashingInequality_of_nonpos rho h hc
  by_contra! hd
  have hcap := entCapacity_nonneg rho h
  let r := (entCapacity rho + coherentInfo rho) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hr' : r < coherentInfo rho := by dsimp [r]; linarith
  have hmem : r ∈ {s | ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves rho P s} := achievable r hr hr'
  have hle := le_csSup (entRates_bddAbove rho h) hmem
  change r ≤ entCapacity rho at hle
  dsimp [r] at hle
  linarith

end AsymptoticAssembly

section Truncation

private def tensorVector {A B E : Type} (ψ : A × (B × E) → ℂ) (n : ℕ) :
    (Fin n → A) × ((Fin n → B) × (Fin n → E)) → ℂ :=
  fun z => ∏ i, ψ (z.1 i, z.2.1 i, z.2.2 i)

private def sourceGram {A B E : Type} [Fintype E] (ψ : A × (B × E) → ℂ) : Op (A × B) :=
  gramMatrix (fun z => ψ (z.1.1, z.1.2, z.2))

private theorem tensorVector_sourceGram {A B E : Type} [Fintype E]
    (ψ : A × (B × E) → ℂ) (n : ℕ) :
    sourceGram (tensorVector ψ n) = bipCopies (sourceGram ψ) n := by
  classical
  ext x y
  let f (i : Fin n) (e : E) := ψ (x.1 i, x.2 i, e) * conj (ψ (y.1 i, y.2 i, e))
  change (∑ e : Fin n → E, (∏ i, ψ (x.1 i, x.2 i, e i)) *
      conj (∏ i, ψ (y.1 i, y.2 i, e i))) = ∏ i, ∑ e, f i e
  rw [Fintype.prod_sum f]
  exact Finset.sum_congr rfl fun _ _ => by simp only [f, map_prod, Finset.prod_mul_distrib]

private def truncateVector {A B E : Type} (s : Finset B) (t : Finset E)
    (ψ : A × (B × E) → ℂ) : A × (B × E) → ℂ :=
  fun z => if z.2.1 ∈ s ∧ z.2.2 ∈ t then ψ z else 0

private theorem truncateVector_error {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E]
    (s : Finset B) (t : Finset E) (ψ : A × (B × E) → ℂ) :
    vectorMass (ψ - truncateVector s t ψ) ≤
      (∑ a : A, ∑ b : B, ∑ e : E, if b ∈ s then 0 else Complex.normSq (ψ (a, b, e))) +
      (∑ a : A, ∑ b : B, ∑ e : E, if e ∈ t then 0 else Complex.normSq (ψ (a, b, e))) := by
  simp only [vectorMass, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun e _ => ?_
  by_cases hb : b ∈ s <;> by_cases he : e ∈ t <;>
    simp [truncateVector, hb, he, Complex.normSq_nonneg]

end Truncation

section TraceDistanceTransfer

private theorem vectorMass_eq_norm {J : Type} [Fintype J] (v : J → ℂ) :
    vectorMass v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ J)‖ ^ 2 := by
  simp only [vectorMass, EuclideanSpace.norm_sq_eq, Complex.sq_norm]

private theorem mass_truncate_le {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (s : Finset B) (t : Finset E) (ψ : A × (B × E) → ℂ) :
    vectorMass (truncateVector s t ψ) ≤ vectorMass ψ := by
  unfold vectorMass
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : z.2.1 ∈ s ∧ z.2.2 ∈ t <;> simp [truncateVector, hz, Complex.normSq_nonneg]

private theorem mass_truncate_split {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (s : Finset B) (t : Finset E) (ψ : A × (B × E) → ℂ) :
    vectorMass (truncateVector s t ψ) + vectorMass (ψ - truncateVector s t ψ) = vectorMass ψ := by
  unfold vectorMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z.2.1 ∈ s ∧ z.2.2 ∈ t <;> simp [truncateVector, hz]

end TraceDistanceTransfer

section PureStateEvaluation

private def applyBob {X B D E : Type} [Fintype B]
    (V : Matrix D B ℂ) (ψ : X × (B × E) → ℂ) (z : X × (D × E)) : ℂ :=
  ∑ b, V z.2.1 b * ψ (z.1, b, z.2.2)

private def applyAlice {A C B E : Type} [Fintype A]
    (U : Matrix C A ℂ) (ψ : A × (B × E) → ℂ) (z : C × (B × E)) : ℂ :=
  ∑ a, U z.1 a * ψ (a, z.2)

private theorem sourceGram_local_maps {A B C D E : Type} [Fintype A] [Fintype B] [Fintype E]
    (K : Matrix C A ℂ) (L : Matrix D B ℂ) (ψ : A × (B × E) → ℂ) :
    sourceGram (applyBob L (applyAlice K ψ)) = (K ⊗ₖ L) * sourceGram ψ * (K ⊗ₖ L)ᴴ := by
  classical
  let Φ : Matrix (A × B) E ℂ := fun ab e => ψ (ab.1, ab.2, e)
  have hsrc : sourceGram ψ = Φ * Φᴴ := rfl
  have hv (c : C × D) (e : E) : applyBob L (applyAlice K ψ) (c.1, c.2, e) =
      ((K ⊗ₖ L) * Φ) c e := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [applyBob, applyAlice, Matrix.kroneckerMap_apply, Finset.mul_sum, Φ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hr : sourceGram (applyBob L (applyAlice K ψ)) =
      ((K ⊗ₖ L) * Φ) * ((K ⊗ₖ L) * Φ)ᴴ := by
    ext c d
    simp only [sourceGram, gramMatrix, hv, Matrix.mul_apply (N := ((K ⊗ₖ L) * Φ)ᴴ),
      Matrix.conjTranspose_apply, Complex.star_def]
  rw [hr, hsrc, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def bellAmplitude {m : ℕ} {E : Type} (ψ : Fin m × (Fin m × E) → ℂ) (e : E) : ℂ :=
  ∑ x : Fin m × Fin m, conj (bell (Fin m) x) * ψ (x.1, x.2, e)

private theorem pure_eprFidelity {m : ℕ} {E : Type} [Fintype E] (ψ : Fin m × (Fin m × E) → ℂ) :
    eprFidelity (sourceGram ψ) = vectorMass (bellAmplitude ψ) := by
  unfold eprFidelity sourceGram gramMatrix vectorMass bellAmplitude
  simp only [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
  have hre (z : ℂ) : Complex.normSq z = (z * conj z).re := by rw [Complex.mul_conj, Complex.ofReal_re]
  simp_rw [hre, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  let f (x y : Fin m × Fin m) (e : E) : ℝ :=
    (conj (bell (Fin m) x) * ψ (x.1, x.2, e) * (conj (ψ (y.1, y.2, e)) * bell (Fin m) y)).re
  calc
    _ = ∑ x, ∑ e, ∑ y, f x y e := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => by
        simp only [f]; congr 1; ring
    _ = ∑ e, ∑ x, ∑ y, f x y e := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp only [f]; congr 1; ring

private theorem sourceGram_trace {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : (sourceGram ψ).trace.re = vectorMass ψ := by
  simp only [sourceGram, gramMatrix_trace, vectorMass, Fintype.sum_prod_type]

private theorem sourceGram_psd {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : (sourceGram ψ).PosSemidef := gramMatrix_psd _

end PureStateEvaluation

section RotatedRecovery

private def decoderIso {m : ℕ} (hm : 0 < m) (B E : Type) [Fintype B] [Fintype E] [Nonempty E]
    (U : Matrix.unitaryGroup (Fin m × (E × B)) ℂ) : Matrix (Fin m × (E × B)) B ℂ :=
  (U : Op (Fin m × (E × B)))ᴴ * embedBobMatrix hm B E

private theorem decoderIso_complete {m : ℕ} (hm : 0 < m) (B E : Type)
    [Fintype B] [Fintype E] [Nonempty E] (U : Matrix.unitaryGroup (Fin m × (E × B)) ℂ) :
    (decoderIso hm B E U)ᴴ * decoderIso hm B E U = 1 := by
  let V : Op (Fin m × (E × B)) := U
  have hU : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.property U)
  unfold decoderIso
  change (Vᴴ * embedBobMatrix hm B E)ᴴ * (Vᴴ * embedBobMatrix hm B E) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (embedBobMatrix hm B E)ᴴ V, hU, Matrix.mul_one, embedBobMatrix_isometry]

private def residualPurification {B E : Type} [Fintype E] [Nonempty B] (τ : Op E)
    (z : (E × B) × E) : ℂ :=
  if z.1.2 = Classical.choice (inferInstance : Nonempty B) then CFC.sqrt τ z.2 z.1.1 else 0

private theorem residualPurification_mass {B E : Type} [Fintype E] [Fintype B] [Nonempty B]
    (τ : Op E) (hτ : τ.PosSemidef) : vectorMass (residualPurification (B := B) τ) = τ.trace.re := by
  classical
  let M := CFC.sqrt τ
  have h : M * Mᴴ = τ := by
    have hM : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)
    rw [show Mᴴ = M from hM.1]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hτ)
  calc
    _ = ∑ e : E, ∑ b : B, ∑ f : E,
        Complex.normSq (if b = Classical.choice (inferInstance : Nonempty B) then M f e else 0) := by
        simp only [vectorMass, Fintype.sum_prod_type, residualPurification, M]
    _ = ∑ e : E, ∑ f : E, Complex.normSq (M f e) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (Classical.choice (inferInstance : Nonempty B))]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    _ = (M * Mᴴ).trace.re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
      exact Finset.sum_comm
    _ = _ := by rw [h]

private theorem recovery_overlap_eq {m : ℕ} (hm : 0 < m) {B E : Type}
    [Fintype B] [Fintype E] [Nonempty B] [Nonempty E] (ψ : Fin m × (B × E) → ℂ) (τ : Op E)
    (U : Matrix.unitaryGroup (Fin m × (E × B)) ℂ) :
    (∑ x, conj (embeddedVector hm ψ x) * ∑ r, (U : Op (Fin m × (E × B))) x.2 r *
        entTargetVector (B := B) τ (x.1, r)) =
      ∑ z : (E × B) × E,
        conj (bellAmplitude (applyBob (recoveryKraus (decoderIso hm B E U) z.1) ψ) z.2) *
          residualPurification (B := B) τ z := by
  classical
  let R := Fin m × (E × B)
  let W : Op R := U
  let M := embedBobMatrix hm B E
  let V := decoderIso hm B E U
  let f (a : Fin m × E) (r : R) := entTargetVector (B := B) τ (a, r)
  have haction (a : Fin m × E) (r : R) :
      (∑ s : R, conj (embeddedVector hm ψ (a, s)) * W s r) =
        conj (∑ b : B, V r b * ψ (a.1, b, a.2)) := by
    simp only [embeddedVector, decoderIso, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by
      change (conj (M s b) * conj (ψ (a.1, b, a.2))) * W s r = _
      dsimp [W]
      ring
  have hswap :
      (∑ x, conj (embeddedVector hm ψ x) * ∑ r, W x.2 r * f x.1 r) =
      ∑ a : Fin m × E, ∑ r : R,
        (∑ s : R, conj (embeddedVector hm ψ (a, s)) * W s r) * f a r := by
    rw [Fintype.sum_prod_type (f := fun x : (Fin m × E) × R =>
      conj (embeddedVector hm ψ x) * ∑ r, W x.2 r * f x.1 r)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change (∑ x, conj (embeddedVector hm ψ x) * ∑ r, W x.2 r * f x.1 r) = _
  rw [hswap]
  simp only [haction]
  let g (r : E × B) (e : E) (a c : Fin m) : ℂ :=
    conj (∑ b : B, V (c, r) b * ψ (a, b, e)) *
      (bell (Fin m) (a, c) * residualPurification (B := B) τ (r, e))
  calc
    _ = ∑ a : Fin m × E, ∑ x : R, g x.2 a.2 a.1 x.1 := by rfl
    _ = ∑ z : (E × B) × E, ∑ x : Fin m × Fin m, g z.1 z.2 x.1 x.2 := by
      let e : ((Fin m × E) × R) ≃ (((E × B) × E) × (Fin m × Fin m)) :=
        { toFun := fun z => ((z.2.2, z.1.2), (z.1.1, z.2.1))
          invFun := fun z => ((z.2.1, z.1.2), (z.2.2, z.1.1))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type (f := fun z : ((Fin m × E) × R) => g z.2.2 z.1.2 z.1.1 z.2.1),
        ← Fintype.sum_prod_type (f := fun z : ((E × B) × E) × (Fin m × Fin m) =>
          g z.1.1 z.1.2 z.2.1 z.2.2)]
      exact e.sum_comp (fun z => g z.1.1 z.1.2 z.2.1 z.2.2)
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [bellAmplitude, applyBob, recoveryKraus, g, map_sum, map_mul, Complex.conj_conj,
        Finset.sum_mul, V]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

end RotatedRecovery

section BranchFidelity

private theorem referenceMarginal_asGram {A B E : Type} [Fintype A] [Fintype B]
    (ψ : A × (B × E) → ℂ) :
    referenceMarginal ψ = gramMatrix (fun z : E × (A × B) => ψ (z.2.1, z.2.2, z.1)) := by
  ext x y
  simp only [referenceMarginal, gramEntry, gramMatrix, Fintype.sum_prod_type]

private theorem referenceMarginal_trace {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : (referenceMarginal ψ).trace.re = vectorMass ψ := by
  rw [referenceMarginal_asGram, gramMatrix_trace]
  let e : E × (A × B) ≃ A × (B × E) :=
    { toFun := fun x => (x.2.1, x.2.2, x.1)
      invFun := fun x => (x.2.2, x.1, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.sum_comp (fun z => Complex.normSq (ψ z))

private theorem entTarget_trace {m : ℕ} (hm : 0 < m) {B E : Type} [Fintype E] [Fintype B]
    [Nonempty B] (τ : Op E) (hτ : τ.PosSemidef) :
    (gramMatrix (entTargetVector (B := B) (m := m) τ)).trace.re = τ.trace.re := by
  classical
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold Matrix.trace Matrix.diag
  simp only [entTarget_gram hm τ hτ, if_true, Fintype.sum_prod_type, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (((m : ℂ) * τ.trace) / (m : ℂ)).re = τ.trace.re
  have h : ((m : ℂ) * τ.trace) / (m : ℂ) = τ.trace := by field_simp
  exact congrArg Complex.re h

private theorem choose_recovery {m : ℕ} (hm : 0 < m) {A B E : Type}
    [Fintype A] [Fintype B] [Fintype E] [Nonempty B] [Nonempty E]
    (ψ : A × (B × E) → ℂ) (hψ : vectorMass ψ ≤ 1) (w : A → Fin m) (v : A → Fin 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Matrix.unitaryGroup (Fin m × (E × B)) ℂ,
      vectorMass (hashedVector ψ w v) + vectorMass ψ -
        QAlgorithms.traceNorm (decodeError ψ w v) - 2 * ε - 1 ≤
      ∑ r : E × B, eprFidelity (sourceGram
        (applyBob (recoveryKraus (decoderIso hm B E U) r) (hashedVector ψ w v))) := by
  let χ := hashedVector ψ w v
  let τ := referenceMarginal ψ
  have hτ : τ.PosSemidef := by
    change (referenceMarginal ψ).PosSemidef
    rw [referenceMarginal_asGram]
    exact gramMatrix_psd _
  let ψ' := embeddedVector hm χ
  let φ := entTargetVector (B := B) (m := m) τ
  let σ := gramMatrix ψ'
  let η := gramMatrix φ
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨U, hU⟩ := approx_overlap σ η (gramMatrix_psd ψ') (gramMatrix_psd φ) ψ' φ
    (purifies_gramMatrix ψ') (purifies_gramMatrix φ) ε hε
  refine ⟨U, ?_⟩
  have hσ : σ.trace.re = vectorMass χ := by
    unfold Matrix.trace Matrix.diag
    simp only [σ, ψ', embeddedVector_gram hm χ, gramEntry, vectorMass, Fintype.sum_prod_type,
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hη : η.trace.re = vectorMass ψ := (entTarget_trace hm τ hτ).trans (referenceMarginal_trace ψ)
  have hsub : σ - η = decodeError ψ w v := by
    ext p q
    simp only [Matrix.sub_apply, σ, η, ψ', φ, embeddedVector_gram hm χ, entTarget_gram hm τ hτ]
    rfl
  let F (z : (E × B) × E) := bellAmplitude (applyBob (recoveryKraus (decoderIso hm B E U) z.1) χ) z.2
  let G := residualPurification (B := B) τ
  let overlap := ∑ z, conj (F z) * G z
  have hU' : (vectorMass χ + vectorMass ψ) / 2 - QAlgorithms.traceNorm (decodeError ψ w v) / 2 - ε <
      ‖overlap‖ := by
    rw [hσ, hη, hsub, recovery_overlap_eq hm χ τ U] at hU
    exact hU
  have hG : vectorMass G ≤ 1 := (residualPurification_mass τ hτ).trans_le
    ((referenceMarginal_trace ψ).trans_le hψ)
  have hF : 0 ≤ vectorMass F := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hsq : ‖overlap‖ ^ 2 ≤ vectorMass F := by
    rw [Complex.sq_norm]
    exact (overlap_normSq_le F G).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hG hF)
  have hlinear : vectorMass χ + vectorMass ψ - QAlgorithms.traceNorm (decodeError ψ w v) - 2 * ε - 1 ≤
      vectorMass F := by
    nlinarith [sq_nonneg (‖overlap‖ - 1)]
  simpa only [F, vectorMass, Fintype.sum_prod_type, pure_eprFidelity] using hlinear

end BranchFidelity

section EvaluatedHashing

private def scaledBranch {A : Type} [Fintype A] {m : ℕ} (w : A → Fin m) (v : A → Fin 4) :
    Matrix (Fin m) A ℂ := branchKraus w v

private theorem applyAlice_scaled {A B E : Type} [Fintype A] {m : ℕ} (w : A → Fin m) (v : A → Fin 4)
    (ψ : A × (B × E) → ℂ) :
    applyAlice (scaledBranch w v) ψ = (fun z => hashedVector ψ w v z /
      (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ)) := by
  funext z
  rw [applyAlice, hashedVector, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : w a = z.1 <;> simp [scaledBranch, branchKraus, h, div_mul_eq_mul_div]

private theorem vectorMass_div_scale {J A : Type} [Fintype J] [Fintype A] (ψ : J → ℂ) :
    vectorMass (fun z => ψ z / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ)) =
      vectorMass ψ / ((4 : ℝ) ^ Fintype.card A) := by
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ Fintype.card A := by positivity
  have hsq : Complex.normSq ((Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℝ) : ℂ) =
      (4 : ℝ) ^ Fintype.card A := by rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hc]
  unfold vectorMass
  simp_rw [map_div₀, hsq, Finset.sum_div]

private theorem applyBob_div {X B D E : Type} [Fintype B] (L : Matrix D B ℂ)
    (ψ : X × (B × E) → ℂ) (c : ℂ) :
    applyBob L (fun z => ψ z / c) = fun z => applyBob L ψ z / c := by
  funext z
  simp only [applyBob, mul_div_assoc, Finset.sum_div]

private theorem eprFidelity_div_scale {m : ℕ} {E A : Type} [Fintype E] [Fintype A]
    (φ : Fin m × (Fin m × E) → ℂ) :
    eprFidelity (sourceGram (fun z => φ z / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ))) =
      eprFidelity (sourceGram φ) / ((4 : ℝ) ^ Fintype.card A) := by
  have hv (e : E) : bellAmplitude (fun z => φ z / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ)) e =
      bellAmplitude φ e / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ) := by
    simp only [bellAmplitude, mul_div_assoc, Finset.sum_div]
  simp only [pure_eprFidelity]
  rw [show bellAmplitude (fun z => φ z / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ)) =
    (fun z => bellAmplitude φ z / (Real.sqrt ((4 : ℝ) ^ Fintype.card A) : ℂ)) from funext hv]
  exact vectorMass_div_scale (A := A) (bellAmplitude φ)

private theorem alice_branch_mass_sum {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    {m : ℕ} (w : A → Fin m) (ψ : A × (B × E) → ℂ) :
    (∑ v : A → Fin 4, vectorMass (hashedVector ψ w v)) / (4 : ℝ) ^ Fintype.card A = vectorMass ψ := by
  classical
  let a (v : A → Fin 4) := scaledBranch w v
  let M : Matrix A (B × E) ℂ := fun x y => ψ (x, y)
  have hU : ∑ v, (a v)ᴴ * a v = 1 := branchKraus_complete w
  have htrace (X : Type) [Fintype X] (K : Matrix X (B × E) ℂ) :
      (K * Kᴴ).trace.re = ∑ x, ∑ y, Complex.normSq (K x y) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  have hv (v : A → Fin 4) : ((a v * M) * (a v * M)ᴴ).trace.re =
      vectorMass (hashedVector ψ w v) / (4 : ℝ) ^ Fintype.card A := by
    rw [htrace, ← Fintype.sum_prod_type (f := fun p : Fin m × (B × E) =>
      Complex.normSq ((a v * M) p.1 p.2))]
    change vectorMass (applyAlice (scaledBranch w v) ψ) = _
    rw [applyAlice_scaled, vectorMass_div_scale (A := A)]
  simp_rw [Finset.sum_div, ← hv]
  rw [← Complex.re_sum]
  have hh (v : A → Fin 4) : ((a v * M) * (a v * M)ᴴ).trace =
      (((a v)ᴴ * a v) * (M * Mᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (a v * M), Matrix.trace_mul_comm _ (a v)ᴴ]
    simp only [Matrix.mul_assoc]
  simp only [hh, ← Matrix.trace_sum, ← Matrix.sum_mul, hU, Matrix.one_mul, htrace]
  simp only [vectorMass, Fintype.sum_prod_type (f := fun z : A × (B × E) => Complex.normSq (ψ z)), M]

private theorem finite_hashing {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [Nonempty B] [Nonempty E] (ψ : A × (B × E) → ℂ) (hψ : vectorMass ψ ≤ 1)
    {m : ℕ} (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (A → Fin 4) → Matrix (Fin m) A ℂ,
    ∃ b : (A → Fin 4) → (E × B) → Matrix (Fin m) B ℂ,
      (∑ v, (a v)ᴴ * a v = 1) ∧ (∀ v, ∑ k, (b v k)ᴴ * b v k = 1) ∧
      2 * vectorMass ψ - 1 - 2 * ε - Real.sqrt ((m : ℝ) * Fintype.card E * gramMass ψ) ≤
        eprFidelity (∑ v, ∑ k, (a v ⊗ₖ b v k) * sourceGram ψ * (a v ⊗ₖ b v k)ᴴ) := by
  obtain ⟨w, hw⟩ := exists_color_trace_error_le hm ψ
  choose U hU using fun v : A → Fin 4 => choose_recovery hm ψ hψ w v ε hε
  let a (v : A → Fin 4) := scaledBranch w v
  let b (v : A → Fin 4) (k : E × B) := recoveryKraus (decoderIso hm B E (U v)) k
  refine ⟨a, b, branchKraus_complete w, fun v => recoveryKraus_complete _ (decoderIso_complete hm B E _), ?_⟩
  let d : ℝ := (4 : ℝ) ^ Fintype.card A
  have hd : 0 < d := by unfold d; positivity
  have hcount : (Fintype.card (A → Fin 4) : ℝ) = d := by simp [d, Nat.cast_pow]
  have hf (v : A → Fin 4) (k : E × B) :
      eprFidelity ((a v ⊗ₖ b v k) * sourceGram ψ * (a v ⊗ₖ b v k)ᴴ) =
        eprFidelity (sourceGram (applyBob (b v k) (hashedVector ψ w v))) / d := by
    rw [← sourceGram_local_maps, show a v = scaledBranch w v from rfl, applyAlice_scaled, applyBob_div,
      eprFidelity_div_scale (A := A)]
  have hU' (v : A → Fin 4) : (vectorMass (hashedVector ψ w v) + vectorMass ψ -
      QAlgorithms.traceNorm (decodeError ψ w v) - 2 * ε - 1) / d ≤
        ∑ k : E × B, eprFidelity ((a v ⊗ₖ b v k) * sourceGram ψ * (a v ⊗ₖ b v k)ᴴ) := by
    simp only [hf, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hU v) hd.le
  simp only [eprFidelity_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun v _ => hU' v)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcount]
  rw [sub_div, sub_div, sub_div, add_div, alice_branch_mass_sum w ψ]
  have hc (q : ℝ) : d * q / d = q := by field_simp
  rw [hc, hc, hc]
  change (∑ v : A → Fin 4, QAlgorithms.traceNorm (decodeError ψ w v)) / d ≤ _ at hw
  linarith

end EvaluatedHashing

section FidelityStability

private theorem applyLocal_preserves_mass_sum {A B E C D L K : Type}
    [Fintype A] [Fintype B] [Fintype E] [Fintype C] [Fintype D] [Fintype L] [Fintype K]
    (a : L → Matrix C A ℂ) (b : L → K → Matrix D B ℂ)
    (ha : ∑ i, (a i)ᴴ * a i = 1) (hb : ∀ i, ∑ j, (b i j)ᴴ * b i j = 1)
    (ψ : A × (B × E) → ℂ) :
    (∑ i, ∑ j, vectorMass (applyBob (b i j) (applyAlice (a i) ψ))) = vectorMass ψ := by
  classical
  let ef := Fintype.equivFin L
  let a' (i : Fin (Fintype.card L)) (_ : Fin 1) := a (ef.symm i)
  let b' (i : Fin (Fintype.card L)) := b (ef.symm i)
  have ha' : (∑ i, ∑ j, (a' i j)ᴴ * a' i j) = 1 := by
    simp only [a', Fin.sum_univ_one]
    rw [show (∑ i : Fin (Fintype.card L), (a (ef.symm i))ᴴ * a (ef.symm i)) =
      ∑ i, (a i)ᴴ * a i from ef.symm.sum_comp (fun i => (a i)ᴴ * a i)]
    exact ha
  have h := kraus_branch_trace a' (fun _ => K) b' ha' (fun i => by simpa [b'] using hb (ef.symm i)) (sourceGram ψ)
  have hr := congrArg Complex.re h
  simp only [Matrix.trace_sum, Complex.re_sum, Fin.sum_univ_one, a', b', ← sourceGram_local_maps,
    sourceGram_trace] at hr
  rwa [ef.symm.sum_comp (fun i => ∑ j, vectorMass (applyBob (b i j) (applyAlice (a i) ψ)))] at hr

private theorem bell_mass_le {m : ℕ} {E : Type} [Fintype E] (ψ : Fin m × (Fin m × E) → ℂ) :
    vectorMass (bellAmplitude ψ) ≤ vectorMass ψ := by
  rw [← pure_eprFidelity, ← sourceGram_trace ψ]
  exact eprFidelity_le_trace _ (sourceGram_psd ψ)

set_option maxHeartbeats 700000 in
private theorem fidelity_stability {A B E L K : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype L] [Fintype K]
    {m : ℕ} (a : L → Matrix (Fin m) A ℂ) (b : L → K → Matrix (Fin m) B ℂ)
    (ha : ∑ i, (a i)ᴴ * a i = 1) (hb : ∀ i, ∑ j, (b i j)ᴴ * b i j = 1)
    (ψ φ : A × (B × E) → ℂ) (hψ : vectorMass ψ ≤ 1) (hφ : vectorMass φ ≤ 1) :
    let out (u : A × (B × E) → ℂ) := ∑ i, ∑ j, (a i ⊗ₖ b i j) * sourceGram u * (a i ⊗ₖ b i j)ᴴ
    eprFidelity (out φ) - 2 * Real.sqrt (vectorMass (ψ - φ)) ≤ eprFidelity (out ψ) := by
  let F (u : A × (B × E) → ℂ) (z : L × (K × E)) :=
    bellAmplitude (applyBob (b z.1 z.2.1) (applyAlice (a z.1) u)) z.2.2
  have hf (u : A × (B × E) → ℂ) :
      eprFidelity (∑ i, ∑ j, (a i ⊗ₖ b i j) * sourceGram u * (a i ⊗ₖ b i j)ᴴ) = vectorMass (F u) := by
    simp only [eprFidelity_sum, ← sourceGram_local_maps, pure_eprFidelity,
      vectorMass, Fintype.sum_prod_type, F]
  have hbdd (u : A × (B × E) → ℂ) : vectorMass (F u) ≤ vectorMass u := by
    rw [← applyLocal_preserves_mass_sum a b ha hb u]
    change (∑ z, Complex.normSq (F u z)) ≤ _
    rw [Fintype.sum_prod_type (f := fun z : L × (K × E) => Complex.normSq (F u z))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_prod_type (f := fun z : K × E => Complex.normSq (F u (i, z)))]
    refine Finset.sum_le_sum fun j _ => ?_
    exact bell_mass_le (applyBob (b i j) (applyAlice (a i) u))
  have hlin : F (ψ - φ) = F ψ - F φ := by
    funext z
    simp only [F, bellAmplitude, applyAlice, applyBob, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  let u : EuclideanSpace ℂ (L × (K × E)) := WithLp.toLp 2 (F ψ)
  let v : EuclideanSpace ℂ (L × (K × E)) := WithLp.toLp 2 (F φ)
  have hu : ‖u‖ ^ 2 ≤ 1 := (vectorMass_eq_norm _).symm.trans_le ((hbdd ψ).trans hψ)
  have hv : ‖v‖ ^ 2 ≤ 1 := (vectorMass_eq_norm _).symm.trans_le ((hbdd φ).trans hφ)
  have hu' := le_of_sq_le_sq (by simpa only [one_pow] using hu) (zero_le_one : (0 : ℝ) ≤ 1)
  have hv' := le_of_sq_le_sq (by simpa only [one_pow] using hv) (zero_le_one : (0 : ℝ) ≤ 1)
  have hdiff : ‖u - v‖ ≤ Real.sqrt (vectorMass (ψ - φ)) := by
    apply Real.le_sqrt_of_sq_le
    have hh := (vectorMass_eq_norm (F (ψ - φ))).symm.trans_le (hbdd (ψ - φ))
    simpa only [hlin, u, v, WithLp.toLp_sub] using hh
  have hdd : ‖v‖ - ‖u‖ ≤ Real.sqrt (vectorMass (ψ - φ)) := by
    exact (norm_sub_norm_le _ _).trans (by simpa only [norm_sub_rev] using hdiff)
  have hbound : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ 2 * Real.sqrt (vectorMass (ψ - φ)) := by
    by_cases h : ‖u‖ ≤ ‖v‖
    · have hm := mul_le_mul hdd (show ‖v‖ + ‖u‖ ≤ 2 by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.sqrt_nonneg _)
      nlinarith
    · have hp := pow_le_pow_left₀ (norm_nonneg v) (le_of_not_ge h) 2
      linarith [Real.sqrt_nonneg (vectorMass (ψ - φ))]
  dsimp only
  rw [hf φ, hf ψ, vectorMass_eq_norm (F φ), vectorMass_eq_norm (F ψ)]
  change ‖v‖ ^ 2 - 2 * Real.sqrt (vectorMass (ψ - φ)) ≤ ‖u‖ ^ 2
  linarith

end FidelityStability

section SpectralCoordinates

private def spectralPurification {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) (h : IsDensityMatrix ρ) : A × (B × (A × B)) → ℂ :=
  fun z => (h.1.1.eigenvectorUnitary : Op (A × B)) (z.1, z.2.1) z.2.2 *
    (Real.sqrt ((spectralLaw ρ h).prob z.2.2) : ℂ)

private theorem spectralPurification_ab {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) (h : IsDensityMatrix ρ) : sourceGram (spectralPurification ρ h) = ρ := by
  let U : Op (A × B) := h.1.1.eigenvectorUnitary
  let p := spectralLaw ρ h
  have hspec : ρ = U * Matrix.diagonal (fun i => (p.prob i : ℂ)) * Uᴴ := h.1.1.spectral_theorem
  apply Eq.trans _ hspec.symm
  ext x y
  rw [Matrix.mul_apply]
  simp only [sourceGram, gramMatrix, spectralPurification, U, p, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : (Real.sqrt ((spectralLaw ρ h).prob i) : ℂ) * (Real.sqrt ((spectralLaw ρ h).prob i) : ℂ) =
      ((spectralLaw ρ h).prob i : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt ((spectralLaw ρ h).nonneg i)]
  linear_combination (((h.1.1.eigenvectorUnitary : Op (A × B)) x i) *
    conj ((h.1.1.eigenvectorUnitary : Op (A × B)) y i)) * hh

private theorem spectralPurification_E {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) (h : IsDensityMatrix ρ) :
    referenceMarginal (spectralPurification ρ h) = Matrix.diagonal (fun i => ((spectralLaw ρ h).prob i : ℂ)) := by
  let U : Op (A × B) := h.1.1.eigenvectorUnitary
  let p := spectralLaw ρ h
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (Subtype.property h.1.1.eigenvectorUnitary)
  ext i j
  have hentry : (∑ x : A × B, conj (U x j) * U x i) = if j = i then 1 else 0 := by
    have he := congrFun (congrFun hU j) i
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def] using he
  simp only [referenceMarginal, gramEntry, spectralPurification, map_mul, Complex.conj_ofReal]
  have hsum : (∑ a : A, ∑ b : B,
      ((U (a, b) i) * (Real.sqrt (p.prob i) : ℂ)) *
        (conj (U (a, b) j) * (Real.sqrt (p.prob j) : ℂ))) =
      ((Real.sqrt (p.prob i) : ℂ) * (Real.sqrt (p.prob j) : ℂ)) * ∑ x : A × B, conj (U x j) * U x i := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change _ = Matrix.diagonal (fun i => (p.prob i : ℂ)) i j
  rw [hsum, hentry]
  by_cases hij : i = j
  · subst j
    simp only [if_true, mul_one, Matrix.diagonal_apply_eq]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (p.nonneg i)]
  · simp [hij, Ne.symm hij]

end SpectralCoordinates

section BobSpectralCoordinates

private def bobGram {A B E : Type} [Fintype A] [Fintype E] (ψ : A × (B × E) → ℂ) : Op B :=
  gramMatrix (fun z : B × (A × E) => ψ (z.2.1, z.1, z.2.2))

private theorem bobGram_eq {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : bobGram ψ = QAlgorithms.traceLeft (sourceGram ψ) := by
  ext x y
  simp only [bobGram, gramMatrix, Fintype.sum_prod_type, QAlgorithms.traceLeft, Matrix.of_apply, sourceGram]

private theorem bobGram_tensorVector {A B E : Type} [Fintype A] [Fintype E]
    (ψ : A × (B × E) → ℂ) (n : ℕ) : bobGram (tensorVector ψ n) = wordMatrix (bobGram ψ) n := by
  classical
  ext b b'
  let e : ((Fin n → A) × (Fin n → E)) ≃ (Fin n → A × E) :=
    { toFun := fun z i => (z.1 i, z.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (i : Fin n) (x : A × E) := ψ (x.1, b i, x.2) * conj (ψ (x.1, b' i, x.2))
  change (∑ z : (Fin n → A) × (Fin n → E), (∏ i, ψ (z.1 i, b i, z.2 i)) *
      conj (∏ i, ψ (z.1 i, b' i, z.2 i))) = ∏ i, ∑ x : A × E, f i x
  rw [Fintype.prod_sum f, ← e.sum_comp (fun z => ∏ i, f i (z i))]
  exact Finset.sum_congr rfl fun _ _ => by simp only [f, e, Equiv.coe_fn_mk, map_prod, Finset.prod_mul_distrib]

private theorem referenceMarginal_tensorVector {A B E : Type} [Fintype A] [Fintype B]
    (ψ : A × (B × E) → ℂ) (n : ℕ) :
    referenceMarginal (tensorVector ψ n) = wordMatrix (referenceMarginal ψ) n := by
  classical
  ext u v
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    { toFun := fun z i => (z.1 i, z.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (i : Fin n) (x : A × B) := ψ (x.1, x.2, u i) * conj (ψ (x.1, x.2, v i))
  simp only [referenceMarginal, gramEntry, wordMatrix, tensorVector]
  rw [← Fintype.sum_prod_type (f := fun z : (Fin n → A) × (Fin n → B) =>
    (∏ i, ψ (z.1 i, z.2 i, u i)) * conj (∏ i, ψ (z.1 i, z.2 i, v i)))]
  have h (i : Fin n) : (∑ a : A, ∑ b : B, ψ (a, b, u i) * conj (ψ (a, b, v i))) = ∑ x, f i x := by
    rw [Fintype.sum_prod_type (f := f i)]
  simp only [h]
  rw [Fintype.prod_sum f, ← e.sum_comp (fun z => ∏ i, f i (z i))]
  exact Finset.sum_congr rfl fun _ _ => by simp only [f, e, Equiv.coe_fn_mk, map_prod, Finset.prod_mul_distrib]

private theorem bobGram_applyBob {A B D E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) (V : Matrix D B ℂ) :
    bobGram (applyBob V ψ) = V * bobGram ψ * Vᴴ := by
  classical
  let M : Matrix B (A × E) ℂ := fun b z => ψ (z.1, b, z.2)
  have hM : bobGram ψ = M * Mᴴ := rfl
  have h : bobGram (applyBob V ψ) = (V * M) * (V * M)ᴴ := rfl
  rw [h, hM, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem referenceMarginal_applyBob_isometry {A B D E : Type}
    [Fintype A] [Fintype B] [Fintype D] [DecidableEq B]
    (ψ : A × (B × E) → ℂ) (V : Matrix D B ℂ) (hV : Vᴴ * V = 1) :
    referenceMarginal (applyBob V ψ) = referenceMarginal ψ := by
  classical
  have hinner (a : A) (e f : E) : gramEntry (applyBob V ψ) a a e f = gramEntry ψ a a e f := by
    let u (b : B) := ψ (a, b, e)
    let v (b : B) := ψ (a, b, f)
    calc
      gramEntry (applyBob V ψ) a a e f = star (V *ᵥ v) ⬝ᵥ (V *ᵥ u) := by
        unfold gramEntry dotProduct
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = star v ⬝ᵥ u := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      _ = gramEntry ψ a a e f := by
        unfold gramEntry dotProduct
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext e f
  simp only [referenceMarginal, hinner]

private theorem bobGram_trace {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : (bobGram ψ).trace.re = vectorMass ψ := by
  rw [bobGram_eq, traceLeft_trace, sourceGram_trace]

private def bobSpectralUnitary {B : Type} [Fintype B] (ρ : Op B) (h : IsDensityMatrix ρ) (n : ℕ) :
    Op (Fin n → B) := wordMatrix (h.1.1.eigenvectorUnitary : Op B) n

private theorem bobSpectralUnitary_complete {B : Type} [Fintype B] (ρ : Op B) (h : IsDensityMatrix ρ) (n : ℕ) :
    (bobSpectralUnitary ρ h n)ᴴ * bobSpectralUnitary ρ h n = 1 ∧
      bobSpectralUnitary ρ h n * (bobSpectralUnitary ρ h n)ᴴ = 1 := by
  let U : Op B := h.1.1.eigenvectorUnitary
  have h₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (Subtype.property h.1.1.eigenvectorUnitary)
  have h₂ : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (Subtype.property h.1.1.eigenvectorUnitary)
  constructor
  · change (wordMatrix U n)ᴴ * wordMatrix U n = _
    rw [← wordMatrix_conjTranspose, ← wordMatrix_mul, h₁, wordMatrix_one]
  · change wordMatrix U n * (wordMatrix U n)ᴴ = _
    rw [← wordMatrix_conjTranspose, ← wordMatrix_mul, h₂, wordMatrix_one]

private theorem bobSpectral_diagonal {B : Type} [Fintype B] (ρ : Op B) (h : IsDensityMatrix ρ) (n : ℕ) :
    let W := bobSpectralUnitary ρ h n
    Wᴴ * wordMatrix ρ n * W = Matrix.diagonal (fun x => (((spectralLaw ρ h).iid n).prob x : ℂ)) := by
  let U : Op B := h.1.1.eigenvectorUnitary
  let W := bobSpectralUnitary ρ h n
  have hρ : ρ = U * Matrix.diagonal (fun i => ((spectralLaw ρ h).prob i : ℂ)) * Uᴴ := h.1.1.spectral_theorem
  let d (x : Fin n → B) : ℂ := (((spectralLaw ρ h).iid n).prob x : ℂ)
  change Wᴴ * wordMatrix ρ n * W = Matrix.diagonal d
  have hW := (bobSpectralUnitary_complete ρ h n).1
  have hwρ : wordMatrix ρ n = W * Matrix.diagonal d * Wᴴ := by
    nth_rw 1 [hρ]
    simp only [W, bobSpectralUnitary, wordMatrix_mul, wordMatrix_conjTranspose, wordMatrix_diagonal,
      d, WildeQIT.FinDist.iid_prob, Complex.ofReal_prod, U]
  rw [hwρ, Matrix.mul_assoc W, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul,
    Matrix.mul_assoc, hW, Matrix.mul_one]

end BobSpectralCoordinates

/-! Truncate the purification in the spectral coordinates of Bob and the environment. -/

section TypicalTruncation

private theorem rejected_mass {I : Type} [Fintype I] [DecidableEq I] (q : WildeQIT.FinDist I) (s : Finset I) :
    (∑ i, if i ∈ s then 0 else q.prob i) = 1 - ∑ i ∈ s, q.prob i := by
  have hkeep : (∑ i, if i ∈ s then q.prob i else 0) = ∑ i ∈ s, q.prob i := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [← hkeep, ← q.sum_eq_one, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [hi]

private theorem bobGram_diag_mass {A B E : Type} [Fintype A] [Fintype E]
    (ψ : A × (B × E) → ℂ) (b : B) :
    (bobGram ψ b b).re = ∑ a, ∑ e, Complex.normSq (ψ (a, b, e)) := by
  simp only [bobGram, gramMatrix, Fintype.sum_prod_type, Complex.re_sum, Complex.mul_conj,
    Complex.ofReal_re]

private theorem referenceMarginal_diag_mass {A B E : Type} [Fintype A] [Fintype B]
    (ψ : A × (B × E) → ℂ) (e : E) :
    (referenceMarginal ψ e e).re = ∑ a, ∑ b, Complex.normSq (ψ (a, b, e)) := by
  simp only [referenceMarginal, gramEntry, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

private theorem truncateVector_error_of_diagonal {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E]
    (ψ : A × (B × E) → ℂ) (p : WildeQIT.FinDist B) (q : WildeQIT.FinDist E)
    (hB : bobGram ψ = Matrix.diagonal (fun b => (p.prob b : ℂ)))
    (hE : referenceMarginal ψ = Matrix.diagonal (fun e => (q.prob e : ℂ)))
    (s : Finset B) (t : Finset E) : vectorMass (ψ - truncateVector s t ψ) ≤
      (1 - ∑ b ∈ s, p.prob b) + (1 - ∑ e ∈ t, q.prob e) := by
  have hsumB (b : B) : (∑ a, ∑ e, Complex.normSq (ψ (a, b, e))) = p.prob b := by
    rw [← bobGram_diag_mass, hB, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hsumE (e : E) : (∑ a, ∑ b, Complex.normSq (ψ (a, b, e))) = q.prob e := by
    rw [← referenceMarginal_diag_mass, hE, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  refine (truncateVector_error s t ψ).trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [Finset.sum_comm]
    trans ∑ b, if b ∈ s then 0 else p.prob b
    · exact Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ s <;> simp [hb, hsumB]
    · exact rejected_mass p s
  · have hswap : (∑ a, ∑ b, ∑ e, if e ∈ t then 0 else Complex.normSq (ψ (a, b, e))) =
        ∑ e, ∑ a, ∑ b, if e ∈ t then 0 else Complex.normSq (ψ (a, b, e)) := by
      simp_rw [← Fintype.sum_prod_type (f := fun x : A × B =>
        ∑ e, if e ∈ t then 0 else Complex.normSq (ψ (x.1, x.2, e))), Finset.sum_comm (s := Finset.univ (α := A × B))]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hswap]
    trans ∑ e, if e ∈ t then 0 else q.prob e
    · exact Finset.sum_congr rfl fun e _ => by by_cases he : e ∈ t <;> simp [he, hsumE]
    · exact rejected_mass q t

private def restrictEnv {A B E : Type} (t : Finset E) (ψ : A × (B × E) → ℂ) :
    A × (B × t) → ℂ := fun z => ψ (z.1, z.2.1, z.2.2.val)

private theorem restrictEnv_sourceGram {A B E : Type} [Fintype E]
    (s : Finset B) (t : Finset E) (ψ : A × (B × E) → ℂ) :
    sourceGram (restrictEnv t (truncateVector s t ψ)) = sourceGram (truncateVector s t ψ) := by
  classical
  ext x y
  let f (e : E) := truncateVector s t ψ (x.1, x.2, e) * conj (truncateVector s t ψ (y.1, y.2, e))
  change (∑ e : t, f e.val) = ∑ e, f e
  rw [← Finset.sum_subtype t (fun _ => Iff.rfl) f]
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ t) ?_ (fun _ _ => rfl)
  intro e he
  have he' := (Finset.mem_sdiff.mp he).2
  simp [f, truncateVector, he']

private theorem restrictEnv_bobGram {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (s : Finset B) (t : Finset E) (ψ : A × (B × E) → ℂ) :
    bobGram (restrictEnv t (truncateVector s t ψ)) = bobGram (truncateVector s t ψ) := by
  rw [bobGram_eq, bobGram_eq, restrictEnv_sourceGram]

private theorem bobGram_posSemidef {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : (bobGram ψ).PosSemidef := gramMatrix_psd _

private theorem bobGram_truncate_le {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq B]
    (ψ : A × (B × E) → ℂ) (p : WildeQIT.FinDist B)
    (hB : bobGram ψ = Matrix.diagonal (fun b => (p.prob b : ℂ)))
    (s : Finset B) (t : Finset E) (cap : ℝ) (hcap : 0 ≤ cap)
    (hbound : ∀ b ∈ s, p.prob b ≤ cap) :
    ((cap : ℂ) • (1 : Op B) - bobGram (truncateVector s t ψ)).PosSemidef := by
  classical
  let full := truncateVector s Finset.univ ψ
  let keep := truncateVector s t ψ
  let reject := truncateVector s (Finset.univ \ t) ψ
  have hsplit : bobGram full = bobGram keep + bobGram reject := by
    ext i j
    simp only [bobGram, gramMatrix, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z.2 ∈ t <;> simp [full, keep, reject, truncateVector, hz]
  let d (b : B) : ℂ := if b ∈ s then (p.prob b : ℂ) else 0
  have hfull : bobGram full = Matrix.diagonal d := by
    ext i j
    have hh := congrFun (congrFun hB i) j
    change (∑ z : A × E, full (z.1, i, z.2) * conj (full (z.1, j, z.2))) = _
    change (∑ z : A × E, ψ (z.1, i, z.2) * conj (ψ (z.1, j, z.2))) = _ at hh
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simpa only [full, truncateVector, hi, hj, Finset.mem_univ, and_self, if_true] using
        hh.trans (by by_cases e : i = j <;> simp [d, hj, e])
    · have e : i ≠ j := fun e => hj (e ▸ hi)
      simp [full, truncateVector, hj, e]
    · have e : i ≠ j := fun e => hi (e ▸ hj)
      simp [full, truncateVector, hi, e]
    · simp [full, truncateVector, hi, d, Matrix.diagonal_apply]
  have hdiag : ((cap : ℂ) • (1 : Op B) - Matrix.diagonal d).PosSemidef := by
    have heq : ((cap : ℂ) • (1 : Op B) - Matrix.diagonal d) =
        Matrix.diagonal (fun b => ((cap - if b ∈ s then p.prob b else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases e : i = j
      · subst j
        by_cases hi : i ∈ s <;> simp [d, hi]
      · simp [e]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro b
    change (0 : ℂ) ≤ ((cap - if b ∈ s then p.prob b else 0 : ℝ) : ℂ)
    rw [Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    by_cases hb : b ∈ s
    · exact sub_nonneg.mpr (by simpa [hb] using hbound b hb)
    · simpa [hb] using hcap
  have h := hdiag.add (bobGram_posSemidef reject)
  rw [← hfull, hsplit] at h
  convert h using 1
  abel

private theorem gramMass_bobGram {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) : gramMass ψ = (bobGram ψ * bobGram ψ).trace.re := by
  rw [gramMass_swap]
  have herm := (bobGram_posSemidef ψ).1
  have hb (b c : B) : (∑ a : A, ∑ e : E, conj (ψ (a, b, e)) * ψ (a, c, e)) =
      bobGram ψ c b := by
    simp only [bobGram, gramMatrix, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hentry (b c : B) : (bobGram ψ b c * bobGram ψ c b).re = Complex.normSq (bobGram ψ c b) := by
    have heq : conj (bobGram ψ c b) = bobGram ψ b c := congrFun (congrFun herm b) c
    rw [← heq, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, hb, hentry]

private theorem gramMass_le_of_bobGram {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq B]
    (ψ : A × (B × E) → ℂ) (cap : ℝ) (hcap : 0 ≤ cap)
    (hG : ((cap : ℂ) • (1 : Op B) - bobGram ψ).PosSemidef) (hmass : vectorMass ψ ≤ 1) :
    gramMass ψ ≤ cap := by
  let G := bobGram ψ
  let S := CFC.sqrt G
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS2 : S * S = G := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (bobGram_posSemidef ψ))
  have h := (hG.mul_mul_conjTranspose_same S).trace_nonneg
  rw [show Sᴴ = S from hS.1, Matrix.trace_mul_cycle, hS2, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul] at h
  have hh := (Complex.nonneg_iff.mp h).1
  have ht : G.trace.re = vectorMass ψ := bobGram_trace ψ
  rw [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ht, ← gramMass_bobGram] at hh
  exact (sub_nonneg.mp hh).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass hcap)

end TypicalTruncation

section ProtocolAssembly

private theorem sourceGram_applyBob {A B D E : Type} [Fintype A] [Fintype B] [Fintype E]
    (V : Matrix D B ℂ) (ψ : A × (B × E) → ℂ) :
    sourceGram (applyBob V ψ) = ((1 : Op A) ⊗ₖ V) * sourceGram ψ * ((1 : Op A) ⊗ₖ V)ᴴ := by
  have halice : applyAlice (1 : Op A) ψ = ψ := by
    funext z
    change ((1 : Op A) *ᵥ (fun a => ψ (a, z.2))) z.1 = ψ z
    rw [Matrix.one_mulVec]
  rw [← sourceGram_local_maps, halice]

private theorem kraus_precompose_isometry {B D C K : Type} [Fintype B] [Fintype D] [Fintype C] [Fintype K]
    [DecidableEq B] [DecidableEq D]
    (b : K → Matrix C D ℂ) (V : Matrix D B ℂ) (hV : Vᴴ * V = 1)
    (hb : ∑ k, (b k)ᴴ * b k = 1) : ∑ k, (b k * V)ᴴ * (b k * V) = 1 := by
  calc
    _ = Vᴴ * (∑ k, (b k)ᴴ * b k) * V := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hb, Matrix.mul_one, hV]

private theorem kraus_after_rotation {A B D C E : Type}
    [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    (a : Matrix C A ℂ) (b : Matrix C D ℂ) (V : Matrix D B ℂ) (ψ : A × (B × E) → ℂ) :
    (a ⊗ₖ (b * V)) * sourceGram ψ * (a ⊗ₖ (b * V))ᴴ =
      (a ⊗ₖ b) * sourceGram (applyBob V ψ) * (a ⊗ₖ b)ᴴ := by
  have h : (a ⊗ₖ b) * ((1 : Op A) ⊗ₖ V) = a ⊗ₖ (b * V) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [← h, sourceGram_applyBob, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def packProtocol {A B L K : Type} [Fintype L] [Fintype K] {n m : ℕ}
    (a : L → Matrix (Fin m) (Fin n → A) ℂ) (b : L → K → Matrix (Fin m) (Fin n → B) ℂ) :
    EntProtocol A B n where
  m := m
  alice := ⟨Fintype.card L, 1, fun i _ => a ((Fintype.equivFin L).symm i)⟩
  bob i := ⟨Fintype.card K, fun k => b ((Fintype.equivFin L).symm i) ((Fintype.equivFin K).symm k)⟩

private theorem matrix_one_eq {J : Type} (d d' : DecidableEq J) :
    @One.one (Op J) (@Matrix.one J ℂ d _ _) = @One.one (Op J) (@Matrix.one J ℂ d' _ _) := by
  rw [Subsingleton.elim d d']

private theorem packProtocol_valid {A B L K : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype K]
    [Nonempty L] {n m : ℕ} (hm : 0 < m)
    (a : L → Matrix (Fin m) (Fin n → A) ℂ) (b : L → K → Matrix (Fin m) (Fin n → B) ℂ)
    (ha : ∑ i, (a i)ᴴ * a i = 1) (hb : ∀ i, ∑ j, (b i j)ᴴ * b i j = 1) :
    (packProtocol a b).Valid := by
  refine ⟨hm, ⟨Fintype.card_pos, ?_⟩, ?_⟩
  · let f (i : L) := (a i)ᴴ * a i
    change (∑ i : Fin (Fintype.card L), ∑ _j : Fin 1, f ((Fintype.equivFin L).symm i)) = _
    simp only [Fin.sum_univ_one]
    rw [(Fintype.equivFin L).symm.sum_comp f]
    exact ha.trans (matrix_one_eq _ _)
  · intro i
    unfold BobChannel.Valid IsKrausFamily
    let l := (Fintype.equivFin L).symm i
    let f (k : K) := (b l k)ᴴ * b l k
    change (∑ j : Fin (Fintype.card K), f ((Fintype.equivFin K).symm j)) = _
    rw [(Fintype.equivFin K).symm.sum_comp f]
    exact (hb l).trans (matrix_one_eq _ _)

private theorem packProtocol_output {A B L K : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype K]
    {n m : ℕ} (a : L → Matrix (Fin m) (Fin n → A) ℂ) (b : L → K → Matrix (Fin m) (Fin n → B) ℂ)
    (ρ : Op (A × B)) : (packProtocol a b).output ρ =
      ∑ i, ∑ k, (a i ⊗ₖ b i k) * bipCopies ρ n * (a i ⊗ₖ b i k)ᴴ := by
  let f (i : L) (k : K) := (a i ⊗ₖ b i k) * bipCopies ρ n * (a i ⊗ₖ b i k)ᴴ
  let el := (Fintype.equivFin L).symm
  let ek := (Fintype.equivFin K).symm
  change (∑ i, ∑ _j : Fin 1, ∑ k, f (el i) (ek k)) = ∑ i, ∑ k, f i k
  calc
    _ = ∑ i, ∑ k, f (el i) k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_one, ek.sum_comp (f (el i))]
    _ = _ := el.sum_comp (fun i => ∑ k, f i k)

set_option maxHeartbeats 1000000 in
private theorem smoothed_kraus {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E] [Nonempty Y]
    [DecidableEq Y] (ψ : X × (Y × E) → ℂ) (hψ : vectorMass ψ = 1)
    (s : Finset Y) (t : Finset E) (ht : t.Nonempty)
    (p : WildeQIT.FinDist Y) (hB : bobGram ψ = Matrix.diagonal (fun b => (p.prob b : ℂ)))
    (cap : ℝ) (hcap : 0 ≤ cap) (hbound : ∀ b ∈ s, p.prob b ≤ cap)
    (loss : ℝ) (hloss : vectorMass (ψ - truncateVector s t ψ) ≤ loss)
    {m : ℕ} (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (X → Fin 4) → Matrix (Fin m) X ℂ,
    ∃ b : (X → Fin 4) → (t × Y) → Matrix (Fin m) Y ℂ,
      (∑ v, (a v)ᴴ * a v = 1) ∧ (∀ v, ∑ k, (b v k)ᴴ * b v k = 1) ∧
      1 - 2 * loss - 2 * ε - Real.sqrt ((m : ℝ) * t.card * cap) - 2 * Real.sqrt loss ≤
        eprFidelity (∑ v, ∑ k, (a v ⊗ₖ b v k) * sourceGram ψ * (a v ⊗ₖ b v k)ᴴ) := by
  let φ := truncateVector s t ψ
  let χ := restrictEnv t φ
  have hφ : vectorMass φ ≤ 1 := (mass_truncate_le s t ψ).trans_eq hψ
  have hχ_eq : sourceGram χ = sourceGram φ := restrictEnv_sourceGram s t ψ
  have hχ : vectorMass χ ≤ 1 := by rwa [← sourceGram_trace χ, hχ_eq, sourceGram_trace]
  have hφ_lower : 1 - loss ≤ vectorMass φ := by
    have hsplit := (mass_truncate_split s t ψ).trans hψ
    change vectorMass φ + vectorMass (ψ - φ) = 1 at hsplit
    change vectorMass (ψ - φ) ≤ loss at hloss
    linarith only [hsplit, hloss]
  have hχ_mass : vectorMass χ = vectorMass φ := by
    rw [← sourceGram_trace χ, hχ_eq, sourceGram_trace]
  have hχ_cap : gramMass χ ≤ cap := by
    refine gramMass_le_of_bobGram χ cap hcap ?_ hχ
    rw [show bobGram χ = bobGram φ from restrictEnv_bobGram s t ψ]
    exact bobGram_truncate_le ψ p hB s t cap hcap hbound
  let : Nonempty (t : Type) := Finset.nonempty_coe_sort.mpr ht
  obtain ⟨a, b, ha, hb, hf⟩ := finite_hashing χ hχ hm ε hε
  refine ⟨a, b, ha, fun i => (hb i).trans (matrix_one_eq _ _), ?_⟩
  have hstab := fidelity_stability a b ha hb ψ φ hψ.le hφ
  change _ - 2 * Real.sqrt (vectorMass (ψ - φ)) ≤ _ at hstab
  rw [hχ_eq, hχ_mass, Fintype.card_coe] at hf
  have hdec : Real.sqrt ((m : ℝ) * t.card * gramMass χ) ≤ Real.sqrt ((m : ℝ) * t.card * cap) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hχ_cap (by positivity)
  have hsmooth : Real.sqrt (vectorMass (ψ - φ)) ≤ Real.sqrt loss := Real.sqrt_le_sqrt hloss
  linarith only [hstab, hf, hφ_lower, hdec, hsmooth]

set_option maxHeartbeats 1000000 in
private theorem smoothedProtocol {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [Nonempty B]
    (ρ : Op (A × B)) (n : ℕ)
    (raw : (Fin n → A) × ((Fin n → B) × E) → ℂ) (hraw : sourceGram raw = bipCopies ρ n)
    (V : Op (Fin n → B)) (hV : Vᴴ * V = 1)
    (s : Finset (Fin n → B)) (t : Finset E) (ht : t.Nonempty)
    (p : WildeQIT.FinDist (Fin n → B))
    (hB : bobGram (applyBob V raw) = Matrix.diagonal (fun b => (p.prob b : ℂ)))
    (cap : ℝ) (hcap : 0 ≤ cap) (hbound : ∀ b ∈ s, p.prob b ≤ cap)
    (loss : ℝ) (hloss : vectorMass (applyBob V raw - truncateVector s t (applyBob V raw)) ≤ loss)
    {m : ℕ} (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : EntProtocol A B n, P.Valid ∧ P.m = m ∧
      1 - 2 * loss - 2 * ε - Real.sqrt ((m : ℝ) * t.card * cap) - 2 * Real.sqrt loss ≤
        eprFidelity (P.output ρ) := by
  let ψ := applyBob V raw
  have hψ : vectorMass ψ = 1 := by
    rw [← bobGram_trace, hB, Matrix.trace_diagonal, Complex.re_sum]
    simpa only [Complex.ofReal_re] using p.sum_eq_one
  obtain ⟨a, b, ha, hb, hf⟩ := smoothed_kraus ψ hψ s t ht p hB cap hcap hbound loss hloss hm ε hε
  let inputDecEq : DecidableEq (Fin n → A) := inferInstance
  let : DecidableEq (Fin n → A) := Classical.decEq _
  let L := (Fin n → A) → Fin 4
  let K := t × (Fin n → B)
  let b' (i : L) (k : K) : Matrix (Fin m) (Fin n → B) ℂ := b i k * V
  have ha' : (∑ i : L, (a i)ᴴ * a i) = @One.one _ (@Matrix.one _ ℂ inputDecEq _ _) :=
    ha.trans (matrix_one_eq (Classical.decEq _) inputDecEq)
  have hb' (i : L) : (∑ k : K, (b' i k)ᴴ * b' i k) = (1 : Op (Fin n → B)) := by
    exact kraus_precompose_isometry (K := K) (b i) V hV (hb i)
  let P := packProtocol (A := A) (B := B) (L := L) (K := K) (n := n) a b'
  have hP : P.Valid := packProtocol_valid (A := A) (B := B) (L := L) (K := K) (n := n) hm a b' ha' hb'
  refine ⟨P, hP, rfl, ?_⟩
  have hPout : P.output ρ = ∑ i, ∑ k, (a i ⊗ₖ b i k) * sourceGram ψ * (a i ⊗ₖ b i k)ᴴ := by
    change (packProtocol a b').output ρ = _
    rw [packProtocol_output, ← hraw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    exact kraus_after_rotation (a i) (b i k) V raw
  exact hf.trans_eq (congrArg (eprFidelity (m := m)) hPout).symm

end ProtocolAssembly

section Achievability

private theorem bob_density {A B : Type} [Fintype A] [Fintype B]
    (ρ : Op (A × B)) (h : IsDensityMatrix ρ) : IsDensityMatrix (QAlgorithms.traceLeft ρ) :=
  ⟨traceLeft_psd ρ h.1, (traceLeft_trace ρ).trans h.2⟩

set_option maxHeartbeats 1000000 in
private theorem hashing_achieves {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (ρ : Op (A × B)) (h : IsDensityMatrix ρ) (r : ℝ) (hr : 0 ≤ r) (hrc : r < coherentInfo ρ) :
    ∃ P : (n : ℕ) → EntProtocol A B n, EntAchieves ρ P r := by
  classical
  let σ := QAlgorithms.traceLeft ρ
  let hσ := bob_density ρ h
  let p := spectralLaw σ hσ
  let q := spectralLaw ρ h
  let HB := QAlgorithms.vnEntropy σ
  let HE := QAlgorithms.vnEntropy ρ
  let δ := (coherentInfo ρ - r) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgap : r + 2 * δ < HB - HE := by
    change r + 2 * δ < coherentInfo ρ
    dsimp [δ]
    linarith
  refine rate_of_fidelity_approximation ρ h r hr fun ε hε => ?_
  let η := min (1 / 2 : ℝ) (min (ε / 16) (ε ^ 2 / 128))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηlin : η ≤ ε / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hηsq : η ≤ ε ^ 2 / 128 := (min_le_right _ _).trans (min_le_right _ _)
  have hηsqrt : Real.sqrt (2 * η) ≤ ε / 8 := by
    have hh : 2 * η ≤ (ε / 8) ^ 2 := by linarith
    simpa only [Real.sqrt_sq (show 0 ≤ ε / 8 by positivity)] using Real.sqrt_le_sqrt hh
  have hdec := (Metric.tendsto_nhds.mp (typical_exponential_decay hr hgap)) (ε / 4) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), typical_block_properties σ hσ δ η hδ hη hη1,
    typical_block_properties ρ h δ η hδ hη hη1, hdec] with n hn hsMass htMass hdecN
  let raw := tensorVector (spectralPurification ρ h) n
  let W := bobSpectralUnitary σ hσ n
  let V := Wᴴ
  let ψ := applyBob V raw
  let s := WildeQIT.typicalSet p n δ
  let t := WildeQIT.typicalSet q n δ
  have ht : t.Nonempty := by
    by_contra hne
    have he := Finset.not_nonempty_iff_eq_empty.mp hne
    change 1 - η ≤ ∑ e ∈ t, (q.iid n).prob e at htMass
    rw [he, Finset.sum_empty] at htMass
    linarith
  have hraw : sourceGram raw = bipCopies ρ n := by
    rw [show raw = tensorVector (spectralPurification ρ h) n from rfl, tensorVector_sourceGram,
      spectralPurification_ab]
  have hV : Vᴴ * V = 1 := by
    change Wᴴᴴ * Wᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (bobSpectralUnitary_complete σ hσ n).2
  have hB : bobGram ψ = Matrix.diagonal (fun b => ((p.iid n).prob b : ℂ)) := by
    change bobGram (applyBob Wᴴ (tensorVector (spectralPurification ρ h) n)) = _
    rw [bobGram_applyBob, bobGram_tensorVector, bobGram_eq, spectralPurification_ab,
      Matrix.conjTranspose_conjTranspose]
    exact bobSpectral_diagonal σ hσ n
  have hE : referenceMarginal ψ = Matrix.diagonal (fun e => ((q.iid n).prob e : ℂ)) := by
    change referenceMarginal (applyBob V (tensorVector (spectralPurification ρ h) n)) = _
    rw [referenceMarginal_applyBob_isometry _ _ hV, referenceMarginal_tensorVector,
      spectralPurification_E, wordMatrix_diagonal]
    simp only [q, WildeQIT.FinDist.iid_prob, Complex.ofReal_prod]
  have hloss : vectorMass (ψ - truncateVector s t ψ) ≤ 2 * η := by
    have hloss' := truncateVector_error_of_diagonal ψ (p.iid n) (q.iid n) hB hE s t
    change 1 - η ≤ ∑ b ∈ s, (p.iid n).prob b at hsMass
    change 1 - η ≤ ∑ e ∈ t, (q.iid n).prob e at htMass
    linarith
  let cap := (2 : ℝ) ^ ((n : ℝ) * (-HB + δ))
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hb (b : Fin n → B) (hb : b ∈ s) : (p.iid n).prob b ≤ cap := by
    have hupper := typical_probability_upper p hn hb
    rwa [show WildeQIT.entropy p = HB from spectralLaw_entropy σ hσ] at hupper
  obtain ⟨P, hP, hmP, hfid⟩ := smoothedProtocol ρ n raw hraw V hV s t ht (p.iid n) hB cap hcap hb
    (2 * η) hloss (targetDimension_pos r n) (ε / 8) (by positivity)
  refine ⟨P, hP, hmP, ?_⟩
  have hcard : (t.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (HE + δ)) := by
    have hc := typical_card_upper (spectralLaw ρ h) hn δ
    rw [spectralLaw_entropy ρ h] at hc
    simpa only [t, q, HE] using hc
  have hc : Real.sqrt ((targetDimension r n : ℝ) * t.card * cap) ≤
      Real.sqrt ((targetDimension r n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (HE + δ)) * cap) := by
    apply Real.sqrt_le_sqrt
    gcongr
  have hsmall : Real.sqrt ((targetDimension r n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (HE + δ)) * cap) < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), cap] using hdecN
  linarith

end Achievability

/-- The Devetak–Winter hashing inequality for the operational one-way EPR capacity. -/
theorem solution {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (rho : Op (A × B)) (h : QAlgorithms.IsDensityMatrix rho) :
    coherentInfo rho ≤ entCapacity rho :=
  hashingInequality_of_rates rho h (hashing_achieves rho h)
