-- Prove2me | solution 1 for AdaptiveRefresh.Main.refresh_count_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T20:25:55.797609+00:00
-- url     : https://prove2.me/submissions/793f74c9-1b43-47d0-91e7-3c4acd46de1c

import Mathlib
import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Theorems.hex_51.hex_c5.Thm_AdaptiveRefresh_Main_refresh_count_transcript_cover

namespace AdaptiveRefresh.Main

/-- A centered Bernoulli moment bound with a variance factor proportional to its rate. -/
theorem centeredBernoulli_expMoment_le (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : |s| ≤ 1) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) ≤
      Real.exp (p * s ^ 2) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have exp_bound (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := (le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le hx)
    linarith
  have ha : |s * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_right hs hq).trans (by linarith)
  have hb : |s * (0 - p)| ≤ 1 := by
    rw [zero_sub, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hs hp).trans (by simpa using hp1)
  calc
    _ ≤ p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2) +
        (1 - p) * (1 + s * (0 - p) + (s * (0 - p)) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_bound _ ha) hp)
        (mul_le_mul_of_nonneg_left (exp_bound _ hb) hq)
    _ = 1 + p * (1 - p) * s ^ 2 := by ring
    _ ≤ 1 + p * s ^ 2 := by
      have h : p * p * s ^ 2 ≥ 0 := by positivity
      nlinarith
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (p * s ^ 2)

/-- The concentration exponent obtained by using the Chernoff parameter η/4. -/
theorem degreeTest_exponent (p η Δ d : ℝ)
    (hp : 0 ≤ p) (hd : d ≤ Δ) :
    -(η / 4) * (η * p * Δ / 2) + d * (p * (η / 4) ^ 2) ≤ -(η ^ 2 * p * Δ) / 16 := by
  have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ p * (η / 4) ^ 2 by positivity)
  nlinarith

/-- The stipulated sampling rate makes the two-sided Chernoff estimate at most m⁻¹⁶. -/
theorem degreeTest_exp_le_inv_pow (m : ℕ) (hm : 2 ≤ m) :
    2 * Real.exp (-625 * Real.log (m : ℝ) ^ 2) ≤ ((m : ℝ)⁻¹) ^ 16 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hm2)
  have hExp : -625 * Real.log (m : ℝ) ^ 2 ≤ -(17 * Real.log (m : ℝ)) := by
    have h := mul_nonneg (show 0 ≤ Real.log (m : ℝ) - 1/2 by linarith)
      (show 0 ≤ Real.log (m : ℝ) by linarith)
    nlinarith
  calc
    _ ≤ (m : ℝ) * Real.exp (-(17 * Real.log (m : ℝ))) :=
      mul_le_mul hm2 (Real.exp_le_exp.mpr hExp) (by positivity) (by positivity)
    _ = _ := by
      have h17 : Real.exp (17 * Real.log (m : ℝ)) = (m : ℝ) ^ 17 := by
        simpa [Real.exp_log hm0] using Real.exp_nat_mul (Real.log (m : ℝ)) 17
      rw [Real.exp_neg, h17]
      rw [show (17 : ℕ) = 16 + 1 from rfl, pow_succ, inv_pow]
      field_simp [hm0.ne'] <;> ring

end AdaptiveRefresh.Main

open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem tapeThreshold_prob (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    continuousTapeLaw.real {ω | ω i < p} = p := by
  have hMap : continuousTapeLaw.map (fun ω : ℕ → ℝ => ω i) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    unfold continuousTapeLaw
    exact Measure.infinitePi_map_eval _ i
  have hpre : {ω : ℕ → ℝ | ω i < p} = (fun ω : ℕ → ℝ => ω i) ⁻¹' Set.Iio p := rfl
  change (continuousTapeLaw {ω : ℕ → ℝ | ω i < p}).toReal = p
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio, hMap,
    Measure.restrict_apply measurableSet_Iio]
  have hInter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hx, hl, _⟩
      exact ⟨hl, hx⟩
    · rintro ⟨hl, hx⟩
      exact ⟨hx, hl, hx.trans_le hp1⟩
  rw [hInter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]

noncomputable def centeredTapeBit (p : ℝ) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω i < p then 1 - p else 0 - p

private theorem centeredTapeBit_measurable (p : ℝ) (i : ℕ) :
    Measurable (centeredTapeBit p i) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem centeredTapeBit_indep (p : ℝ) :
    iIndepFun (centeredTapeBit p) continuousTapeLaw := by
  unfold continuousTapeLaw
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => if x < p then 1 - p else 0 - p)
    (fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem centeredTapeBit_exp_split (p s : ℝ) (i : ℕ) :
    (fun ω => Real.exp (s * centeredTapeBit p i ω)) =
      (fun _ => Real.exp (s * (0 - p))) +
        Set.indicator {ω : ℕ → ℝ | ω i < p}
          (fun _ => Real.exp (s * (1 - p)) - Real.exp (s * (0 - p))) := by
  funext ω
  by_cases h : ω i < p <;> simp [centeredTapeBit, h]

private theorem centeredTapeBit_exp_integrable (p s : ℝ) (i : ℕ) :
    Integrable (fun ω => Real.exp (s * centeredTapeBit p i ω)) continuousTapeLaw := by
  rw [centeredTapeBit_exp_split]
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  exact (integrable_const _).add ((integrable_const _).indicator hA)

private theorem centeredTapeBit_mgf (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    mgf (centeredTapeBit p i) continuousTapeLaw s =
      p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) := by
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  rw [mgf, centeredTapeBit_exp_split]
  let c := Real.exp (s * (0 - p))
  let d := Real.exp (s * (1 - p)) - c
  change (∫ ω, c + ({u : ℕ → ℝ | u i < p}.indicator (fun _ => d)) ω ∂continuousTapeLaw) = _
  rw [integral_add (integrable_const c) ((integrable_const d).indicator hA),
    integral_const, integral_indicator_const _ hA, tapeThreshold_prob p hp hp1]
  dsimp only [c, d]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- Under the continuous tape law, any fixed block of incident-edge samples obeys the
two-sided degree-test bound at the sampling rate of Lemma 4.2. -/
theorem continuousTapeLaw_degreeTest (indices : Finset ℕ) (p η Δ : ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hdegree : (indices.card : ℝ) ≤ Δ)
    (hrate : η ^ 2 * p * Δ = 10000 * Real.log (m : ℝ) ^ 2) :
    continuousTapeLaw {ω | η * p * Δ / 2 <
      |∑ i ∈ indices, centeredTapeBit p i ω|} ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16) := by
  classical
  let X : (ℕ → ℝ) → ℝ := ∑ i ∈ indices, centeredTapeBit p i
  let a := η * p * Δ / 2
  let s := η / 4
  let bound := Real.exp (-625 * Real.log (m : ℝ) ^ 2)
  have hInd := centeredTapeBit_indep p
  have hX := centeredTapeBit_measurable p
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsAbs : |s| ≤ 1 := by rw [abs_of_nonneg hs]; dsimp [s]; linarith
  have hInt (v : ℝ) : Integrable (fun ω => Real.exp (v * X ω)) continuousTapeLaw :=
    hInd.integrable_exp_mul_sum hX (fun i _ => centeredTapeBit_exp_integrable p v i)
  have hMgf (v : ℝ) (hv : |v| ≤ 1) :
      mgf X continuousTapeLaw v ≤ Real.exp ((indices.card : ℝ) * (p * v ^ 2)) := by
    change mgf (∑ i ∈ indices, centeredTapeBit p i) continuousTapeLaw v ≤ _
    rw [hInd.mgf_sum hX indices]
    calc
      _ ≤ ∏ _i ∈ indices, Real.exp (p * v ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
        rw [centeredTapeBit_mgf p v hp hp1]
        exact centeredBernoulli_expMoment_le p v hp hp1 hv
      _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]
  have hExponent : -s * a + (indices.card : ℝ) * (p * s ^ 2) ≤
      -625 * Real.log (m : ℝ) ^ 2 := by
    dsimp [s, a]
    apply (degreeTest_exponent p η Δ (indices.card : ℝ) hp hdegree).trans
    rw [hrate]
    ring_nf
    exact le_rfl
  have hUpper : continuousTapeLaw.real {ω | a ≤ X ω} ≤ bound := by
    refine (measure_ge_le_exp_mul_mgf a hs (hInt s)).trans ?_
    calc
      _ ≤ Real.exp (-s * a) * Real.exp ((indices.card : ℝ) * (p * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hMgf s hsAbs) (by positivity)
      _ = Real.exp (-s * a + (indices.card : ℝ) * (p * s ^ 2)) := by rw [Real.exp_add]
      _ ≤ bound := Real.exp_le_exp.mpr hExponent
  have hLower : continuousTapeLaw.real {ω | X ω ≤ -a} ≤ bound := by
    refine (measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr hs) (hInt (-s))).trans ?_
    have hNeg := hMgf (-s) (by simpa only [abs_neg] using hsAbs)
    simp only [neg_neg, neg_sq] at hNeg ⊢
    refine (mul_le_mul_of_nonneg_left hNeg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hExponent])
  have hSub : {ω | a < |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} := by
    intro ω hω
    change a < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, neg_neg] using neg_le_neg h.le)
  have hBad : continuousTapeLaw.real {ω | a < |X ω|} ≤ 2 * bound :=
    (measureReal_mono hSub).trans <| (measureReal_union_le _ _).trans (by linarith)
  have hBad' : continuousTapeLaw.real {ω | a < |X ω|} ≤ (m : ℝ)⁻¹ ^ 16 :=
    hBad.trans (degreeTest_exp_le_inv_pow m hm)
  simp only [X, Finset.sum_apply] at hBad'
  simpa [a, Measure.real] using ENNReal.ofReal_le_ofReal hBad'

end AdaptiveRefresh.Main

open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

/-- Tape entries in disjoint finite coordinate sets give independent random vectors. -/
theorem continuousTapeLaw_indepBlocks (A B : Finset ℕ) (hAB : Disjoint A B) :
    IndepFun (fun (ω : ℕ → ℝ) (i : A) => ω i)
      (fun (ω : ℕ → ℝ) (i : B) => ω i) continuousTapeLaw := by
  have h : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  exact iIndepFun.indepFun_finset A B hAB h (fun i => measurable_pi_apply i)

end AdaptiveRefresh.Main

open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

/-- All local tests imposed by a finite list of disjoint tape blocks have product probability. -/
theorem continuousTapeLaw_blockTests (test : (B : Finset ℕ) → Set (B → ℝ))
    (hMeas : ∀ B, MeasurableSet (test B))
    (blocks : List (Finset ℕ)) (hDisjoint : blocks.Pairwise Disjoint) :
    continuousTapeLaw {ω : ℕ → ℝ | ∀ B ∈ blocks, (fun i : B => ω i.val) ∈ test B} =
      (blocks.map fun (B : Finset ℕ) => continuousTapeLaw ((fun (ω : ℕ → ℝ) (i : B) => ω i.val) ⁻¹' test B)).prod := by
  classical
  induction blocks with
  | nil => simp
  | cons B blocks ih =>
    have hTail := (List.pairwise_cons.mp hDisjoint).2
    let rest : Finset ℕ := blocks.toFinset.biUnion id
    have hSub (A : Finset ℕ) (hA : A ∈ blocks) : A ⊆ rest := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨A, List.mem_toFinset.mpr hA, hi⟩
    have hSep : Disjoint B rest := by
      rw [Finset.disjoint_left]
      intro k hk hkr
      obtain ⟨A, hA, hki⟩ := Finset.mem_biUnion.mp hkr
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hDisjoint).1 A
        (List.mem_toFinset.mp hA)) hk hki
    let restrict (A : Finset ℕ) (hA : A ∈ blocks) (u : rest → ℝ) (i : A) : ℝ :=
      u ⟨i, hSub A hA i.property⟩
    let restTest : Set (rest → ℝ) := {u | ∀ (A : Finset ℕ) (hA : A ∈ blocks),
      restrict A hA u ∈ test A}
    have hf (A : Finset ℕ) (hA : A ∈ blocks) : Measurable (restrict A hA) := by
      refine measurable_pi_iff.mpr fun i => ?_
      exact measurable_pi_apply (⟨i, hSub A hA i.property⟩ : rest)
    have hRestMeas : MeasurableSet restTest := by
      have heq : restTest =
          ⋂ (A : Finset ℕ), ⋂ (hA : A ∈ blocks), restrict A hA ⁻¹' test A := by
        ext u
        simp [restTest]
      rw [heq]
      exact MeasurableSet.iInter fun A => MeasurableSet.iInter fun hA => hf A hA (hMeas A)
    have hRestEq : (fun (ω : ℕ → ℝ) (i : rest) => ω i.val) ⁻¹' restTest =
        {ω : ℕ → ℝ | ∀ A ∈ blocks, (fun i : A => ω i.val) ∈ test A} := rfl
    have hCons : {ω : ℕ → ℝ | ∀ A ∈ B :: blocks, (fun i : A => ω i.val) ∈ test A} =
        ((fun (ω : ℕ → ℝ) (i : B) => ω i.val) ⁻¹' test B) ∩
          ((fun (ω : ℕ → ℝ) (i : rest) => ω i.val) ⁻¹' restTest) := by
      rw [hRestEq]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, List.mem_cons]
      constructor
      · intro h
        exact ⟨h B (Or.inl rfl), fun A hA => h A (Or.inr hA)⟩
      · rintro ⟨hB, hs⟩ A (rfl | hA)
        · exact hB
        · exact hs A hA
    rw [hCons, (continuousTapeLaw_indepBlocks B rest hSep).measure_inter_preimage_eq_mul
      _ _ (hMeas B) hRestMeas, hRestEq, ih hTail]
    rfl

end AdaptiveRefresh.Main

open scoped BigOperators
open MeasureTheory

namespace AdaptiveRefresh.Main

noncomputable def degreeBlockTest (p η Δ : ℝ) (A : Finset ℕ) : Set (A → ℝ) :=
  {x | η * p * Δ / 2 < |∑ i : A, if x i < p then 1 - p else 0 - p|}

private theorem degreeBlockTest_measurable (p η Δ : ℝ) (A : Finset ℕ) :
    MeasurableSet (degreeBlockTest p η Δ A) := by
  change MeasurableSet {x : A → ℝ | η * p * Δ / 2 <
    |∑ i : A, if x i < p then 1 - p else 0 - p|}
  apply measurableSet_lt measurable_const
  apply continuous_abs.measurable.comp
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem degreeBlockTest_preimage (p η Δ : ℝ) (A : Finset ℕ) :
    ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) =
      {ω : ℕ → ℝ | η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} := by
  ext ω
  simp only [degreeBlockTest, Set.mem_preimage, Set.mem_ofPred_eq, centeredTapeBit]
  have he : (∑ i : A, (fun j : ℕ => if ω j < p then 1 - p else 0 - p) i.val) =
      ∑ i ∈ A, if ω i < p then 1 - p else 0 - p :=
    Finset.sum_coe_sort A (fun j => if ω j < p then 1 - p else 0 - p)
  rw [he]

theorem degreeTests_event_measurable (p η Δ : ℝ) (blocks : List (Finset ℕ)) :
    MeasurableSet {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} := by
  have hEq : {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} =
      ⋂ (A : Finset ℕ), ⋂ (_ : A ∈ blocks),
        ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) := by
    ext ω
    simp [degreeBlockTest_preimage]
  rw [hEq]
  exact MeasurableSet.iInter fun A => MeasurableSet.iInter fun _ =>
    (measurable_pi_iff.mpr fun (i : A) => measurable_pi_apply i.val)
      (degreeBlockTest_measurable p η Δ A)

/-- The probability that every test in a fixed transcript fails. -/
theorem continuousTapeLaw_degreeTests (blocks : List (Finset ℕ)) (p η Δ : ℝ) (m b : ℕ)
    (hm : 2 ≤ m) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hSize : ∀ A ∈ blocks, (A.card : ℝ) ≤ Δ)
    (hDisj : blocks.Pairwise Disjoint) (hNum : b ≤ blocks.length)
    (hRate : η ^ 2 * p * Δ = 10000 * Real.log (m : ℝ) ^ 2) :
    continuousTapeLaw {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} ≤
      ENNReal.ofReal ((m : ℝ)⁻¹ ^ (16 * b)) := by
  let test := degreeBlockTest p η Δ
  let a : ENNReal := ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16)
  have hEvent : {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} =
      {ω : ℕ → ℝ | ∀ A ∈ blocks, (fun i : A => ω i.val) ∈ test A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, test]
    exact forall₂_congr (fun A _ => by
      exact (Set.ext_iff.mp (degreeBlockTest_preimage p η Δ A) ω).symm)
  rw [hEvent, continuousTapeLaw_blockTests test (degreeBlockTest_measurable p η Δ) blocks hDisj]
  have hsingle (A : Finset ℕ) (hA : A ∈ blocks) : continuousTapeLaw
      ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' test A) ≤ a := by
    change continuousTapeLaw ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) ≤ a
    rw [degreeBlockTest_preimage]
    exact continuousTapeLaw_degreeTest A p η Δ m hm hp hp1 hη hη1 (hSize A hA) hRate
  have hprod (xs : List (Finset ℕ))
      (hxs : ∀ A ∈ xs, A ∈ blocks) :
      (xs.map fun (A : Finset ℕ) => continuousTapeLaw
        ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' test A)).prod ≤ a ^ xs.length := by
    induction xs with
    | nil => simp
    | cons A xs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      gcongr
      · exact hsingle A (hxs A (by simp))
      · exact ih (fun B hB => hxs B (by simp [hB]))
  refine (hprod blocks (fun _ h => h)).trans ?_
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha : a ≤ 1 := by
    change ENNReal.ofReal _ ≤ 1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hm1))
  calc
    _ ≤ a ^ b := pow_le_pow_of_le_one (show 0 ≤ a from bot_le) ha hNum
    _ = _ := by rw [show a = ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16) from rfl,
        ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

end AdaptiveRefresh.Main

open scoped BigOperators
open MeasureTheory

namespace AdaptiveRefresh.Main

/-- Closing arithmetic in the union bound over refresh transcripts of length `2t + 3`. -/
theorem refreshTranscriptUnionBound (m t r counterRepairs degreeRepairs : ℕ)
    (hm : 2 ≤ m) (hr : r = 2 * t + 3)
    (hrepairs : r = t + counterRepairs + degreeRepairs)
    (hcounter : 8 * counterRepairs ≤ r) :
    (m : ℝ) ^ (2 * r) * (m : ℝ)⁻¹ ^ (16 * degreeRepairs) ≤ (m : ℝ)⁻¹ ^ 10 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have hinv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hExp : 2 * r + 10 ≤ 16 * degreeRepairs := by omega
  calc
    _ ≤ (m : ℝ) ^ (2 * r) * (m : ℝ)⁻¹ ^ (2 * r + 10) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) hinv hExp) (by positivity)
    _ = _ := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hm0), one_pow, one_mul]

/-- A finite measurable cover of the bad event transfers the transcript bounds to success. -/
theorem refreshTranscript_successOfCover {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m t r f b : ℕ)
    (hm : 2 ≤ m) (hr : r = 2 * t + 3) (hrepairs : r = t + f + b) (hcounter : 8 * f ≤ r)
    (good : Set Ω) (candidates : Finset ι) (realized : ι → Set Ω)
    (hcover : goodᶜ ⊆ ⋃ j ∈ candidates, realized j)
    (hmeas : ∀ j ∈ candidates, MeasurableSet (realized j))
    (hcount : candidates.card ≤ m ^ (2 * r))
    (hprob : ∀ j ∈ candidates, μ (realized j) ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ (16 * b))) :
    ENNReal.ofReal (1 - (m : ℝ)⁻¹ ^ 10) ≤ μ good := by
  classical
  let cover := ⋃ j ∈ candidates, realized j
  let tail := (m : ℝ)⁻¹ ^ (16 * b)
  have htail : 0 ≤ tail := by dsimp [tail]; positivity
  have hcover_meas : MeasurableSet cover :=
    MeasurableSet.biUnion candidates.countable_toSet hmeas
  have hsize : (candidates.card : ℝ) ≤ (m : ℝ) ^ (2 * r) := by exact_mod_cast hcount
  have hcover_prob : μ cover ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ 10) := by
    calc
      μ cover ≤ ∑ j ∈ candidates, μ (realized j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ candidates, ENNReal.ofReal tail := Finset.sum_le_sum hprob
      _ = ENNReal.ofReal ((candidates.card : ℝ) * tail) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul' htail, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ 10) := ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_right hsize htail).trans
          (refreshTranscriptUnionBound m t r f b hm hr hrepairs hcounter)
  have hsubset : coverᶜ ⊆ good := by
    intro ω hω
    by_contra hbad
    exact hω (hcover hbad)
  refine le_trans ?_ (measure_mono hsubset)
  rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one, prob_compl_eq_one_sub hcover_meas]
  exact tsub_le_tsub_left hcover_prob 1

end AdaptiveRefresh.Main

open scoped BigOperators
open MeasureTheory AdaptiveRefresh.Main

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (_hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 10) ≤ continuousTapeLaw {ω | ∀ i : ℕ,
      (refreshRun n G η t false S ω i).refreshes < 2 * t + 3} := by
  classical
  let m := G.length
  let r := 2 * t + 3
  let f := r / 8
  let b := r - t - f
  let Δ := initialMaxDegree n G
  let p := samplingRate η Δ m
  let success : Set (ℕ → ℝ) := {ω | ∀ i, (refreshRun n G η t false S ω i).refreshes < r}
  let realized (blocks : List (Finset ℕ)) : Set (ℕ → ℝ) :=
    {ω | ∀ A ∈ blocks, η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|}
  obtain ⟨candidates, hcount, hblocks, hcover⟩ := refresh_count_transcript_cover n G η t hctx S
  have hη : 0 < η := hctx.2.2.2.2.1
  have hη1 : η < 1 / 2 := hctx.2.2.2.2.2.1
  have hΔ : 0 < Δ := hctx.2.2.2.2.2.2.1
  have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
  have hp1 : p < 1 := hctx.2.2.2.2.2.2.2.2
  have hm : 2 ≤ m := by
    have hmLog : Real.log (m : ℝ) ≠ 0 := by
      intro h
      simp [p, samplingRate, h] at hp
    by_contra h
    have hm1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with h0 | h1
    · simp [h0] at hmLog
    · simp [h1] at hmLog
  have hRate : η ^ 2 * p * Δ = 10000 * Real.log (m : ℝ) ^ 2 := by
    have raw : 10 ^ 4 * Δ⁻¹ * η⁻¹ ^ 2 * Real.log (m : ℝ) ^ 2 < 1 := by
      simpa [p, samplingRate] using hp1
    dsimp only [p, samplingRate]
    rw [min_eq_right raw.le]
    field_simp [hη.ne', hΔ.ne'] <;> ring
  have hRepairs : r = t + f + b := by
    dsimp [b, f, r]
    omega
  have hF : 8 * f ≤ r := Nat.mul_div_le r 8
  change ENNReal.ofReal (1 - (m : ℝ)⁻¹ ^ 10) ≤ continuousTapeLaw success
  apply refreshTranscript_successOfCover continuousTapeLaw m t r f b hm rfl hRepairs hF
    success candidates realized
  · intro ω hω
    change ¬ (∀ i, (refreshRun n G η t false S ω i).refreshes < r) at hω
    push Not at hω
    obtain ⟨blocks, hb, ht⟩ := hcover ω hω
    exact Set.mem_iUnion.mpr ⟨blocks, Set.mem_iUnion.mpr ⟨hb, ht⟩⟩
  · intro blocks _
    exact degreeTests_event_measurable p η Δ blocks
  · exact hcount
  · intro blocks hb
    obtain ⟨hNum, hDisj, hSize⟩ := hblocks blocks hb
    exact continuousTapeLaw_degreeTests blocks p η Δ m b hm hp.le hp1.le hη.le hη1.le
      hSize hDisj hNum hRate
