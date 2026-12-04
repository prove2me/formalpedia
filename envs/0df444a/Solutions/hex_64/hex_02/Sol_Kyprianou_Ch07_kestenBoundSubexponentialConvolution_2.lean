-- Prove2me | solution 2 for Kyprianou.Ch07.kestenBoundSubexponentialConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:04:57.049155+00:00
-- url     : https://prove2.me/submissions/ab8da9a1-9882-41e8-8ef3-3f62147144cc

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Definitions.hex_fa.hex_fb.Def_Kyprianou_Ch07_KestenSupEnvelope
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_1c.hex_21.Thm_Kyprianou_Ch07_sumConvolutionTailIntegral
import Theorems.hex_7f.hex_ec.Thm_Kyprianou_Ch07_kestenShiftedTailMeasurable
import Theorems.hex_a7.hex_2d.Thm_Kyprianou_Ch07_kestenConvolutionTailProductLowerBound
import Theorems.hex_98.hex_8c.Thm_Kyprianou_Ch07_kestenSupEnvelopeFinite
import Theorems.hex_35.hex_ac.Thm_Kyprianou_Ch07_kestenTruncatedTailIntegralMajorant
import Theorems.hex_4b.hex_f0.Thm_Kyprianou_Ch07_kestenSupEnvelopeOne
import Theorems.hex_b1.hex_69.Thm_Kyprianou_Ch07_kestenFromConvolutionRecurrence
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal
set_option autoImplicit false

private theorem dotKestenBridge0
    (G : Measure Real) [IsProbabilityMeasure G]
    (hPositiveTail : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower G n) (Set.Ioi x)).toReal /
          ((n : Real) * (G (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)))
    (epsilon : Real) (hEpsilon : 0 < epsilon) :
    ∃ A : Real, 1 ≤ A ∧
      ∀ n : Nat, 1 ≤ n →
        ∀ x : Real, 0 < x →
          ((Kyprianou.Ch07.convolutionPower G (n + 1))
            (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal ≤
              A + (1 + epsilon) * Kyprianou.Ch07.kestenSupEnvelope G n := by
  classical
  let F := convolutionPower G
  let tail (x : ℝ) := G (Ioi x)
  let tn (n : ℕ) (x : ℝ) := (F n) (Ioi x)
  have hPos (x : ℝ) (hx : 0 < x) : 0 < (tail x).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hPositiveTail x hx, measure_lt_top _ _⟩
  have hProb (n : ℕ) : IsProbabilityMeasure (F n) := by
    induction n with
    | zero =>
        change IsProbabilityMeasure (Measure.dirac (0 : ℝ))
        infer_instance
    | succ n ih =>
        letI : IsProbabilityMeasure (F n) := ih
        change IsProbabilityMeasure
          (Measure.map (fun z : ℝ × ℝ => z.1 + z.2) ((F n).prod G))
        exact Measure.isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable
  have htfin (n : ℕ) (x : ℝ) : tn n x ≠ ⊤ := by
    letI := hProb n
    exact measure_ne_top _ _
  have hFin (x : ℝ) : tail x ≠ ⊤ := measure_ne_top _ _
  have hTend (n : ℕ) (hn : 2 ≤ n) :
      Tendsto (fun x => (tn n x).toReal / (tail x).toReal) atTop (nhds (n : ℝ)) := by
    have hh := (hConv n hn).const_mul (n : ℝ)
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change (n : ℝ) * ((tn n x).toReal / ((n : ℝ) * (tail x).toReal)) =
      (tn n x).toReal / (tail x).toReal
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn0,ne_of_gt (hPos x hx)]
  have hIntegral (n : ℕ) (x : ℝ) :
      tn (n+1) x = ∫⁻ a : ℝ, tn n (x-a) ∂G := by
    letI := hProb n
    change (sumConvolution (F n) G) (Ioi x) = _
    have hc : sumConvolution (F n) G = sumConvolution G (F n) := by
      unfold sumConvolution
      rw [← Measure.prod_swap (μ := F n) (ν := G)]
      have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) :=
        measurable_fst.add measurable_snd
      rw [Measure.map_map hadd measurable_swap]
      congr 1
      funext z
      exact add_comm _ _
    rw [hc,sumConvolutionTailIntegral]
  have hTwo (x : ℝ) : tn 2 x = (sumConvolution G G) (Ioi x) := by
    change (sumConvolution (convolutionPower G 1) G) (Ioi x) = _
    rw [convolutionPowerOne]
  obtain ⟨k,hk⟩ := exists_nat_gt (3 / epsilon + 2)
  have hnon : 0 ≤ 3 / epsilon := div_nonneg (by norm_num) hEpsilon.le
  have hkpos : 0 < (k : ℝ) := by linarith
  have hk2 : 2 ≤ k := by
    have hr : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hr
  have hk3 : 3 ≤ epsilon * (k : ℝ) := by
    have h := (div_lt_iff₀ hEpsilon).mp (by linarith : 3 / epsilon < (k : ℝ))
    nlinarith
  have hKL : ∀ᶠ y : ℝ in atTop, (k : ℝ) < (tn (k+1) y).toReal / (tail y).toReal := by
    apply (hTend (k+1) (by omega)).eventually
    exact Ioi_mem_nhds (by push_cast; linarith)
  have hKU : ∀ᶠ y : ℝ in atTop,
      (tn (k+2) y).toReal / (tail y).toReal < (k : ℝ)+3 := by
    exact (hTend (k+2) (by omega)).eventually_lt_const (by push_cast; linarith)
  have hT2 : ∀ᶠ y : ℝ in atTop, (tn 2 y).toReal / (tail y).toReal < 3 :=
    (hTend 2 (by decide)).eventually_lt_const (by norm_num)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hKL
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp (hKU.and hT2)
  let T := max T₀ 1
  let U := max U₀ 1
  have hTp : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hUp : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let J (x : ℝ) := ∫⁻ a : ℝ in Iic (x-T), tail (x-a) ∂G
  have hJfin (x : ℝ) : J x ≠ ⊤ := by
    have h : J x ≤ 1 := by
      calc
        J x ≤ ∫⁻ a : ℝ, tail (x-a) ∂G := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ _ : ℝ, (1 : ENNReal) ∂G := lintegral_mono (fun _ => prob_le_one)
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hJ (x : ℝ) (hx : U ≤ x) : (J x).toReal ≤ (1+epsilon) * (tail x).toReal := by
    let M : Measure ℝ := G.restrict (Iic (x-T))
    have hm : Measurable (fun a : ℝ => tail (x-a)) := kestenShiftedTailMeasurable G x
    have hInt : ENNReal.ofReal (k : ℝ) * J x ≤ tn (k+2) x := by
      calc
        _ = ∫⁻ a : ℝ, ENNReal.ofReal (k : ℝ) * tail (x-a) ∂M := (lintegral_const_mul _ hm).symm
        _ ≤ ∫⁻ a : ℝ in Iic (x-T), tn (k+1) (x-a) ∂G := by
          apply setLIntegral_mono' measurableSet_Iic
          intro a ha
          have hta : T ≤ x-a := by change a ≤ x-T at ha; linarith
          have hh := hT₀ (x-a) ((le_max_left _ _).trans hta)
          have hhR := (lt_div_iff₀ (hPos _ (hTp.trans_le hta))).mp hh
          have hhE := ENNReal.ofReal_le_ofReal hhR.le
          rwa [ENNReal.ofReal_mul hkpos.le,ENNReal.ofReal_toReal (hFin _),
            ENNReal.ofReal_toReal (htfin _ _)] at hhE
        _ ≤ ∫⁻ a : ℝ, tn (k+1) (x-a) ∂G := setLIntegral_le_lintegral _ _
        _ = tn (k+2) x := (hIntegral (k+1) x).symm
    have hr := ENNReal.toReal_mono (htfin _ _) hInt
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hkpos.le] at hr
    have hupper := (div_lt_iff₀ (hPos x (hUp.trans_le hx))).mp
      (hU₀ x ((le_max_left _ _).trans hx)).1
    have hMulBound : (k : ℝ) * (J x).toReal ≤ (k : ℝ) * ((1+epsilon) * (tail x).toReal) := by
      calc
        (k : ℝ) * (J x).toReal ≤ (tn (k+2) x).toReal := hr
        _ ≤ ((k : ℝ)+3) * (tail x).toReal := hupper.le
        _ ≤ (k : ℝ) * ((1+epsilon) * (tail x).toReal) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
          nlinarith
    by_contra! hbad
    exact (not_lt_of_ge hMulBound) (mul_lt_mul_of_pos_left hbad hkpos)
  have hShift (x : ℝ) (hx : U ≤ x) :
      (tail (x-T)).toReal ≤ (3/(tail T).toReal) * (tail x).toReal := by
    have hi := kestenConvolutionTailProductLowerBound G x T
    rw [← hTwo x] at hi
    have hIR := ENNReal.toReal_mono (htfin 2 x) hi
    rw [ENNReal.toReal_mul] at hIR
    have hb := (div_lt_iff₀ (hPos x (hUp.trans_le hx))).mp
      (hU₀ x ((le_max_left _ _).trans hx)).2
    have hMul : (tail (x-T)).toReal * (tail T).toReal ≤ 3 * (tail x).toReal := by
      rw [mul_comm]
      exact hIR.trans hb.le
    calc
      _ ≤ (3 * (tail x).toReal) / (tail T).toReal := (le_div_iff₀ (hPos T hTp)).mpr hMul
      _ = _ := by simp only [div_eq_mul_inv]; ring
  let A := max 1 (max (1/(tail U).toReal) (3/(tail T).toReal))
  refine ⟨A,le_max_left _ _,?_⟩
  intro n hn x hx
  obtain ⟨C,hCp,hEnv,hCB⟩ := kestenSupEnvelopeFinite G hPositiveTail hConv n hn
  let xi := kestenSupEnvelope G n
  have hXi : 0 ≤ xi := (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (hEnv 1 zero_lt_one)
  by_cases hux : U ≤ x
  · have hMajor (y : ℝ) (hy : 0 < y) : tn n y ≤ ENNReal.ofReal xi * tail y := by
      have h := (div_le_iff₀ (hPos y hy)).mp (hEnv y hy)
      have h' := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_toReal (htfin _ _), ENNReal.ofReal_mul hXi,
        ENNReal.ofReal_toReal (hFin _)] at h'
    have hm := kestenTruncatedTailIntegralMajorant G (F n) x T hTp
      (ENNReal.ofReal xi) hMajor (kestenShiftedTailMeasurable G x)
    have hc : (∫⁻ a : ℝ in Ioi (x-T), tn n (x-a) ∂G) ≤ tail (x-T) := by
      letI := hProb n
      calc
        _ ≤ ∫⁻ _ : ℝ in Ioi (x-T), (1 : ENNReal) ∂G :=
          setLIntegral_mono' measurableSet_Ioi (fun _ _ => prob_le_one)
        _ = _ := by simp [tail]
    have hsplit := lintegral_add_compl (fun a : ℝ => tn n (x-a)) (μ:=G)
      (measurableSet_Iic : MeasurableSet (Iic (x-T)))
    rw [compl_Iic,← hIntegral n x] at hsplit
    have hE : tn (n+1) x ≤ ENNReal.ofReal xi * J x + tail (x-T) := by
      rw [← hsplit]
      exact add_le_add hm hc
    have hR := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJfin _),hFin _⟩) hE
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJfin _)) (hFin _),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hXi] at hR
    apply (div_le_iff₀ (hPos x hx)).mpr
    have hA : 3 / (tail T).toReal ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
    have h := add_le_add (mul_le_mul_of_nonneg_left (hJ x hux) hXi)
      ((hShift x hux).trans (mul_le_mul_of_nonneg_right hA ENNReal.toReal_nonneg))
    exact hR.trans (by convert h using 1 <;> ring)
  · have hDen : (tail U).toReal ≤ (tail x).toReal := ENNReal.toReal_mono (hFin _) (measure_mono (Ioi_subset_Ioi (le_of_not_ge hux)))
    have hB : (tn (n+1) x).toReal ≤ 1 := by
      letI := hProb (n+1)
      simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : tn (n+1) x ≤ 1))
    have hA : 1 / (tail U).toReal ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd : (tn (n+1) x).toReal / (tail x).toReal ≤ 1 / (tail U).toReal :=
      (div_le_div_of_nonneg_right hB (hPos x hx).le).trans
        (div_le_div_of_nonneg_left zero_le_one (hPos U hUp) hDen)
    exact hd.trans (le_trans hA (le_add_of_nonneg_right (mul_nonneg (by linarith) hXi)))

private theorem dotKestenBridge1
    (G : Measure Real) [IsProbabilityMeasure G]
    (hPositiveTail : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConv : ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower G n) (Set.Ioi x)).toReal /
          ((n : Real) * (G (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)))
    (epsilon : Real) (hEpsilon : 0 < epsilon) :
    ∃ A : Real, 1 ≤ A ∧
      ∀ n : Nat, 1 ≤ n →
        Kyprianou.Ch07.kestenSupEnvelope G (n + 1) ≤
          A + (1 + epsilon) * Kyprianou.Ch07.kestenSupEnvelope G n := by
  obtain ⟨A, hA, hPointwise⟩ :=
    dotKestenBridge0
      G hPositiveTail hConv epsilon hEpsilon
  refine ⟨A, hA, ?_⟩
  intro n hn
  let S : Set Real := { y | ∃ x : Real, 0 < x ∧
    y = ((Kyprianou.Ch07.convolutionPower G (n + 1))
      (Set.Ioi x)).toReal / (G (Set.Ioi x)).toReal }
  change sSup S ≤ A + (1 + epsilon) * Kyprianou.Ch07.kestenSupEnvelope G n
  have hNonempty : S.Nonempty := by
    refine ⟨((Kyprianou.Ch07.convolutionPower G (n + 1))
      (Set.Ioi (1 : Real))).toReal / (G (Set.Ioi (1 : Real))).toReal, ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  apply csSup_le hNonempty
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hPointwise n hn x hx

private theorem dotKestenBridge2
    (G : Measure Real) [IsProbabilityMeasure G]
    (hPositiveTail : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConvolutionAsymptotics : ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((convolutionPower G n) (Set.Ioi x)).toReal /
          ((n : Real) * (G (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real))) :
    ∀ epsilon : Real, 0 < epsilon →
      ∃ A B : Real, 0 ≤ A ∧ 0 ≤ B ∧
        ∃ xi : Nat → Real,
          xi 0 ≤ B ∧
          (∀ n : Nat, xi (n + 1) ≤ A + (1 + epsilon) * xi n) ∧
          ∀ n : Nat, 1 ≤ n →
            ∀ x : Real, 0 < x →
              ((convolutionPower G n) (Set.Ioi x)).toReal /
                (G (Set.Ioi x)).toReal ≤ xi n := by
  intro epsilon hEpsilon
  obtain ⟨A, hA, hStep⟩ :=
    dotKestenBridge1
      G hPositiveTail hConvolutionAsymptotics epsilon hEpsilon
  let xi : Nat → Real := fun n =>
    if n = 0 then 0 else Kyprianou.Ch07.kestenSupEnvelope G n
  refine ⟨A, 0, by linarith, le_refl 0, xi, ?_, ?_, ?_⟩
  · simp [xi]
  · intro n
    by_cases hn : n = 0
    · subst n
      have hOne := Kyprianou.Ch07.kestenSupEnvelopeOne
        G hPositiveTail
      simpa [xi, hOne] using hA
    · have hnPos : 1 ≤ n := by omega
      simpa [xi, hn] using hStep n hnPos
  · intro n hn x hx
    obtain ⟨C, hC, hBound, hFinite⟩ :=
      Kyprianou.Ch07.kestenSupEnvelopeFinite
        G hPositiveTail hConvolutionAsymptotics n hn
    have hnNe : n ≠ 0 := by omega
    simpa [xi, hnNe] using hBound x hx

theorem solution
    (G : Measure Real) [IsProbabilityMeasure G]
    (hPositiveTail : ∀ x : Real, 0 < x → 0 < G (Set.Ioi x))
    (hConvolutionAsymptotics : ∀ n : Nat, 2 ≤ n →
      Tendsto (fun x : Real =>
        ((convolutionPower G n) (Set.Ioi x)).toReal /
          ((n : Real) * (G (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real))) :
    ∀ epsilon : Real, 0 < epsilon →
      ∃ C : Real, 0 < C ∧
        ∀ n : Nat, 1 ≤ n →
          ∀ x : Real, 0 < x →
            ((convolutionPower G n) (Set.Ioi x)).toReal /
              (G (Set.Ioi x)).toReal ≤ C * (1 + epsilon) ^ n := by
  intro epsilon hEpsilon
  obtain ⟨A, B, hA, hB, xi, hBase, hStep, hTail⟩ :=
    dotKestenBridge2
      G hPositiveTail hConvolutionAsymptotics epsilon hEpsilon
  exact Kyprianou.Ch07.kestenFromConvolutionRecurrence
    G epsilon hEpsilon A B hA hB xi hBase hStep hTail
