-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_shared_00_group1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:04:06.081619+00:00
-- url     : https://prove2.me/submissions/f640f4c6-b58d-4d52-b170-56a92318ba57

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00

set_option Elab.async false

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect0Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ) ≤ (12631935868023/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1/4 : ℝ)^(3 : ℝ) ≤ (156250000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have mass : (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ) ≤ (20156250000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (20156250000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (12631935868023/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(20156250000003/10000000000000:ℚ)) (y:=(12631935868023/10000000000000:ℚ)) (p:=(1/3:ℚ)) ⟨20156250000003, 20000000000000, 1⟩ ⟨12631935868023, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect2Lower : (11554422034441/10000000000000 : ℝ) ≤ lpNorm (301/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (38792675603/312500000000 : ℝ) ≤ (1/2 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(38792675603/312500000000:ℚ)) (p:=(301/100:ℚ)) ⟨1, 1, -1⟩ ⟨38792675603, 19531250000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (4206630853233/10000000000000 : ℝ) ≤ (3/4 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(4206630853233/10000000000000:ℚ)) (p:=(301/100:ℚ)) ⟨3, 2, -1⟩ ⟨4206630853233, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (15447996472529/10000000000000 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (11554422034441/10000000000000 : ℝ) ≤ (15447996472529/10000000000000 : ℝ)^(100/301 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(15447996472529/10000000000000:ℚ)) (y:=(11554422034441/10000000000000:ℚ)) (p:=(100/301:ℚ)) ⟨15447996472529, 10000000000000, 0⟩ ⟨11554422034441, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(15447996472529/10000000000000 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect2Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (576899828123/400000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (576899828123/400000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(576899828123/400000000000:ℚ)) (p:=(1/3:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨576899828123, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect2 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (11554422034441/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(576899828123/400000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(3/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect2Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect2 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2394962753641/5000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (3/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(11554422034441/10000000000000:ℚ), (576899828123/400000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect2 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2394962753641/5000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2394962753641/5000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(400000000000/576899828123:ℚ), (10000000000000/11554422034441:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2394962753641/5000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2394962753641/5000000000000 : ℝ)≤(400000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(400000000000/576899828123:ℚ)) (y:=(2394962753641/5000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨800000000000, 576899828123, -1⟩ ⟨2394962753641, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/11554422034441 : ℝ)^(2 : ℝ)≤(749037476263/1000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(300000000000/576899828123:ℚ), (10000000000000/11554422034441:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2686593123149/10000000000000 : ℝ)≤(300000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(300000000000/576899828123:ℚ)) (y:=(2686593123149/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨600000000000, 576899828123, -1⟩ ⟨2686593123149, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/11554422034441 : ℝ)^(2 : ℝ)≤(749037476263/1000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(300000000000/576899828123:ℚ), (10000000000000/11554422034441:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2686593123149/10000000000000 : ℝ)≤(300000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(300000000000/576899828123:ℚ)) (y:=(2686593123149/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨600000000000, 576899828123, -1⟩ ⟨2686593123149, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/11554422034441 : ℝ)^(2 : ℝ)≤(749037476263/1000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect3Lower : (10396410352643/10000000000000 : ℝ) ≤ lpNorm (301/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (38792675603/312500000000 : ℝ) ≤ (1/2 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(38792675603/312500000000:ℚ)) (p:=(301/100:ℚ)) ⟨1, 1, -1⟩ ⟨38792675603, 19531250000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (351292675603/312500000000 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ) + (0 : ℝ)^(301/100 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (10396410352643/10000000000000 : ℝ) ≤ (351292675603/312500000000 : ℝ)^(100/301 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(351292675603/312500000000:ℚ)) (y:=(10396410352643/10000000000000:ℚ)) (p:=(100/301:ℚ)) ⟨351292675603, 312500000000, 0⟩ ⟨10396410352643, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ) + (0 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(351292675603/312500000000 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect3Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (5782581261479/5000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (3/4 : ℝ)^(3 : ℝ) ≤ (4218750000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have h2 : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have mass : (1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) ≤ (15468750000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (15468750000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (5782581261479/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(15468750000003/10000000000000:ℚ)) (y:=(5782581261479/5000000000000:ℚ)) (p:=(1/3:ℚ)) ⟨15468750000003, 10000000000000, 0⟩ ⟨5782581261479, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect3 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (10396410352643/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(5782581261479/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(3/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect3Lower.trans bracket.1,bracket.2.trans pairNormRect3Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect3 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(7465604900493/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(57922157817/312500000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (0 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (3/4 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(10396410352643/10000000000000:ℚ), (5782581261479/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect3 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(7465604900493/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(57922157817/312500000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(7465604900493/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/5782581261479:ℚ), (10000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(7465604900493/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (7465604900493/10000000000000 : ℝ)≤(5000000000000/5782581261479 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/5782581261479:ℚ)) (y:=(7465604900493/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5782581261479, -1⟩ ⟨7465604900493, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(9251947802949/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(57922157817/312500000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(3/4 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/5782581261479:ℚ), (7500000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(57922157817/312500000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (57922157817/312500000000 : ℝ)≤(2500000000000/5782581261479 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/5782581261479:ℚ)) (y:=(57922157817/312500000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5782581261479, -2⟩ ⟨57922157817, 39062500000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (7500000000000/10396410352643 : ℝ)^(2 : ℝ)≤(5204220639159/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (5000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(201/100 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(1156493475369/5000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect4Lower : (11277636934907/10000000000000 : ℝ) ≤ lpNorm (301/100 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (4206630853233/10000000000000 : ℝ) ≤ (3/4 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(4206630853233/10000000000000:ℚ)) (p:=(301/100:ℚ)) ⟨3, 2, -1⟩ ⟨4206630853233, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (154098860077/10000000000000 : ℝ) ≤ (1/4 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/4:ℚ)) (y:=(154098860077/10000000000000:ℚ)) (p:=(301/100:ℚ)) ⟨1, 1, -2⟩ ⟨154098860077, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1436072971331/1000000000000 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) + (1/4 : ℝ)^(301/100 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (11277636934907/10000000000000 : ℝ) ≤ (1436072971331/1000000000000 : ℝ)^(100/301 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1436072971331/1000000000000:ℚ)) (y:=(11277636934907/10000000000000:ℚ)) (p:=(100/301:ℚ)) ⟨1436072971331, 1000000000000, 0⟩ ⟨11277636934907, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) + (1/4 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1436072971331/1000000000000 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect4Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (3214101988323/2500000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have mass : (1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) ≤ (21250000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (21250000000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (3214101988323/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(21250000000003/10000000000000:ℚ)) (y:=(3214101988323/2500000000000:ℚ)) (p:=(1/3:ℚ)) ⟨21250000000003, 20000000000000, 1⟩ ⟨3214101988323, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect4 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/4 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (11277636934907/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(3214101988323/2500000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(1/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect4Lower.trans bracket.1,bracket.2.trans pairNormRect4Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect4 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(377180760041/625000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval),(⟨(3384875141193/10000000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval),(⟨(185994000529/5000000000000:ℚ), (1965639136593/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (1/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(11277636934907/10000000000000:ℚ), (3214101988323/2500000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect4 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(377180760041/625000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval),(⟨(3384875141193/10000000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval),(⟨(185994000529/5000000000000:ℚ), (1965639136593/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(377180760041/625000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/3214101988323:ℚ), (10000000000000/11277636934907:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(377180760041/625000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (377180760041/625000000000 : ℝ)≤(2500000000000/3214101988323 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/3214101988323:ℚ)) (y:=(377180760041/625000000000:ℚ)) (p:=(201/100:ℚ)) ⟨5000000000000, 3214101988323, -1⟩ ⟨377180760041, 312500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/11277636934907 : ℝ)^(2 : ℝ)≤(7862556546369/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(3384875141193/10000000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(625000000000/1071367329441:ℚ), (10000000000000/11277636934907:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(3384875141193/10000000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (3384875141193/10000000000000 : ℝ)≤(625000000000/1071367329441 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(625000000000/1071367329441:ℚ)) (y:=(3384875141193/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨1250000000000, 1071367329441, -1⟩ ⟨3384875141193, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/11277636934907 : ℝ)^(2 : ℝ)≤(7862556546369/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(185994000529/5000000000000:ℚ), (1965639136593/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/4:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/4 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(625000000000/3214101988323:ℚ), (5000000000000/11277636934907:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(185994000529/5000000000000:ℚ), (1965639136593/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (185994000529/5000000000000 : ℝ)≤(625000000000/3214101988323 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(625000000000/3214101988323:ℚ)) (y:=(185994000529/5000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨5000000000000, 3214101988323, -3⟩ ⟨185994000529, 156250000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/11277636934907 : ℝ)^(2 : ℝ)≤(1965639136593/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect5Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ) ≤ (5642946794343/5000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (3/4 : ℝ)^(3 : ℝ) ≤ (4218750000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have h2 : (1/4 : ℝ)^(3 : ℝ) ≤ (156250000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have mass : (1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ) ≤ (14375000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (14375000000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (5642946794343/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(14375000000003/10000000000000:ℚ)) (y:=(5642946794343/5000000000000:ℚ)) (p:=(1/3:ℚ)) ⟨14375000000003, 10000000000000, 0⟩ ⟨5642946794343, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (3/4 : ℝ)^(3 : ℝ) + (1/4 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect5 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/4 : ℝ)) :
    (10396410352643/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(5642946794343/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(3/4 : ℝ),(1/4 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(3/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/4 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect3Lower.trans bracket.1,bracket.2.trans pairNormRect5Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect5 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/4 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(7841564846569/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(973424900201/5000000000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (0 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/4 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (3/4 : ℝ) (1/4 : ℝ)=(1/4 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(10396410352643/10000000000000:ℚ), (5642946794343/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect5 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(7841564846569/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(973424900201/5000000000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(7841564846569/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/5642946794343:ℚ), (10000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(7841564846569/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (7841564846569/10000000000000 : ℝ)≤(5000000000000/5642946794343 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/5642946794343:ℚ)) (y:=(7841564846569/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5642946794343, -1⟩ ⟨7841564846569, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(9251947802949/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(973424900201/5000000000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(3/4 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/5642946794343:ℚ), (7500000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(973424900201/5000000000000:ℚ), (5204220639159/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (973424900201/5000000000000 : ℝ)≤(2500000000000/5642946794343 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/5642946794343:ℚ)) (y:=(973424900201/5000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5642946794343, -2⟩ ⟨973424900201, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (7500000000000/10396410352643 : ℝ)^(2 : ℝ)≤(5204220639159/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/4 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (2500000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(201/100 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/10396410352643 : ℝ)^(2 : ℝ)≤(115649347537/2000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect6 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/4 : ℝ)) :
    (10396410352643/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(12631935868023/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/4 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect3Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect6 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/4 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(48846731287/78125000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(194037289071/1250000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (0 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/4 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1/4 : ℝ)=(1/4 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(10396410352643/10000000000000:ℚ), (12631935868023/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect6 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(48846731287/78125000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(194037289071/1250000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(48846731287/78125000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/12631935868023:ℚ), (10000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(48846731287/78125000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (48846731287/78125000000 : ℝ)≤(10000000000000/12631935868023 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/12631935868023:ℚ)) (y:=(48846731287/78125000000:ℚ)) (p:=(201/100:ℚ)) ⟨20000000000000, 12631935868023, -1⟩ ⟨48846731287, 39062500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(9251947802949/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(194037289071/1250000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/12631935868023:ℚ), (10000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(194037289071/1250000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (194037289071/1250000000000 : ℝ)≤(5000000000000/12631935868023 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/12631935868023:ℚ)) (y:=(194037289071/1250000000000:ℚ)) (p:=(201/100:ℚ)) ⟨20000000000000, 12631935868023, -2⟩ ⟨194037289071, 156250000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(9251947802949/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/4 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (2500000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(201/100 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/10396410352643 : ℝ)^(2 : ℝ)≤(115649347537/2000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect7Lower : (3062127757431/2500000000000 : ℝ) ≤ lpNorm (301/100 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (4206630853233/10000000000000 : ℝ) ≤ (3/4 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(4206630853233/10000000000000:ℚ)) (p:=(301/100:ℚ)) ⟨3, 2, -1⟩ ⟨4206630853233, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (4206630853233/10000000000000 : ℝ) ≤ (3/4 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(4206630853233/10000000000000:ℚ)) (p:=(301/100:ℚ)) ⟨3, 2, -1⟩ ⟨4206630853233, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (9206630853233/5000000000000 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (3062127757431/2500000000000 : ℝ) ≤ (9206630853233/5000000000000 : ℝ)^(100/301 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(9206630853233/5000000000000:ℚ)) (y:=(3062127757431/2500000000000:ℚ)) (p:=(100/301:ℚ)) ⟨9206630853233, 5000000000000, 0⟩ ⟨3062127757431, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ) + (3/4 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(9206630853233/5000000000000 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect7 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (3062127757431/2500000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(576899828123/400000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(3/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect7Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect7 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2394962753641/5000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (3/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(3062127757431/2500000000000:ℚ), (576899828123/400000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect7 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2394962753641/5000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2394962753641/5000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(400000000000/576899828123:ℚ), (2500000000000/3062127757431:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2394962753641/5000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2394962753641/5000000000000 : ℝ)≤(400000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(400000000000/576899828123:ℚ)) (y:=(2394962753641/5000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨800000000000, 576899828123, -1⟩ ⟨2394962753641, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3062127757431 : ℝ)^(2 : ℝ)≤(833188789269/1250000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(300000000000/576899828123:ℚ), (2500000000000/3062127757431:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2686593123149/10000000000000 : ℝ)≤(300000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(300000000000/576899828123:ℚ)) (y:=(2686593123149/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨600000000000, 576899828123, -1⟩ ⟨2686593123149, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3062127757431 : ℝ)^(2 : ℝ)≤(833188789269/1250000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(300000000000/576899828123:ℚ), (2500000000000/3062127757431:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2686593123149/10000000000000 : ℝ)≤(300000000000/576899828123 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(300000000000/576899828123:ℚ)) (y:=(2686593123149/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨600000000000, 576899828123, -1⟩ ⟨2686593123149, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3062127757431 : ℝ)^(2 : ℝ)≤(833188789269/1250000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p445_supportWords : Array ℕ := #[1024366982926055429180052350893033089212087606307997601102600921890742784395828397929164639575656333508238976767494608012754188722255207476968602135670237465055337345121761136159223602639979908557437674457402424943603268266409018403474408270120675912775247603360549298609725828607595021834656922007375912708851248771612008242047546377771575890777519985669574363075533778762080156347982961821837070109941369159962625,
  1082920421019054050454860159316912087926143377159805100774116244157322934493477830428814199582357715491002860516917287438988447063247539589152051111822506355893767243072665042353788157077125143488341595205065436029055564661092605599027322891136178818737646890473279979625968520004630347038082874121326612438746902095744882213539484347334295890865557421023821893933591381285938406415526833894011494194817173605763417,
  793540683486425687816005413328043610589938097896418777929151810623535659424584624668596294019911249678603951279081653400774757857666659645641070094884699092602578048265098200154377401606424134136740344131802864872446939703047269207661157833714600922753811279043691762146622867748406851086379772329647434735546938225910232173078666090666859750839278160731583884025404021022819777414830576779606432787370833738000943,
  643957765803061014195826078053637157285343243461464674090174036421992362493531694763573121601752389901078051412212211668337755081041752763074723611479369688764218131096755844570558895571554288091204310539572066680108764597624013533854864965299421464841711116232048957135740600150872783200968781110114702056721754924886957417481499095832237674803466434348843291019968081042691521143382023902969330267672324236066808,
  1077159134789190350023322706359959825825173267594413848502226302191987415707080182608056456354313286417208541002921607600272929806601737420593285354294082761944418867756409899253364536774057687331425345429148186903704542934946186676241697875464791078029012947960256788717924665206045215904254137546003508155930415019662723007505515352154119947990943013823910554087889299636223757820405231659988470652707003925771718,
  1125106300079695204151702581819652498169633694909135064219788306019840023040681890421730813610231550718344265274251351741828080034270582459878798605553610052829941410930244542501819799342779266796211212528457239228270676428286707379511905509144287777889718217632913104905602389954268221912045835190379190005830650221201409525309025449799167181799987015222755974187533060304048073756153555021317553782934004343998924,
  1129615002585233174149002130583722853070241696356484409397597020396194265091410059189190682618072270106500259427153354148634913181575774704173679524458908549878542900128084889733697827394208633644123183927157828770510912869682443398749813916023043767132764389143305146658065843815233982537171648695548459223115225323294574080968201544298868482928240827304879777848486134493660133560306902875571143254972887892236162,
  646685171210170799102993831306536135891881810948505776621791060844483123874688900292433097562494857885393125826558133279238891695366557988036036350942359822236260276521510397082474080006059758311896715412903341999197557759413565673255063059224414023141782990749151286328761097998958798083232219214713125842409031770211518706782007846764382928459915968116874912657621961643871390404377760231777595345892855224828662,
  874107306408673885464255944280782829030568550803295114474230032760854734573761833538985666161518426839335732453512279999111155915652178422939428261372996600471218283277566933003868670926102424388238924538922889810078615110188720018676515587141732262977505404901667387438500739585239915931226707326903260029488982106593824977382033806758429830485833368030842852808902072608154202732510783543904767141930441831515306,
  651323315614483389990647671589270863307140744949580113877607383116557040935734390526043256541256999174347462243271781645333909402181620225812856600804590767340452530977470217303339798504076306379653192086227287953162084985420640273686861233250593143763640927809490439803362268846983747810952774157169804376973185287011860466303605538759716723978124862672213817913515930589986958104748752686335736475140960417790135,
  671750301129449031316182200712335635008004397333164800941762897571552276568867215314092597729283667829165760490383474415181610219306818573619975798221786858664443899346588819204361540353715074903087763483203]

private def p445_model : ClippedChartReplay 64 168 25 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p445_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(47928875693/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8449431336283/10000000000000:ℚ),(209386399433/625000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4366108409997/5000000000000:ℚ),(209386399433/625000000000:ℚ),(5129996937/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8627657436023/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(2181788549/19531250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3607520690801/5000000000000:ℚ),(1346042279337/2500000000000:ℚ),(32725369073/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(816626028767/1250000000000:ℚ),(645622715167/1250000000000:ℚ),(57920900091/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(5/8:ℚ)⟩,⟨(217579036331/312500000000:ℚ),(1237555313777/2500000000000:ℚ),(117957191949/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3621241030709/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(224472085269/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(1526271138773/2500000000000:ℚ),(1237555313777/2500000000000:ℚ),(203701652699/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(5/8:ℚ),(3/4:ℚ)⟩,⟨(6739694852117/10000000000000:ℚ),(145880382319/312500000000:ℚ),(336891050173/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6968497816403/10000000000000:ℚ),(1346042279337/2500000000000:ℚ),(2181788549/19531250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(718178295591/1000000000000:ℚ),(1058091317/1953125000:ℚ),(5129996937/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3322199354149/5000000000000:ℚ),(587791367159/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7192192820069/10000000000000:ℚ),(26346267737/62500000000:ℚ),(318070896717/1250000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(186140370657/312500000000:ℚ),(28138162527/50000000000:ℚ),(318070896717/1250000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3294927727327/5000000000000:ℚ),(160029425953/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2058008686203/2500000000000:ℚ),(2183587877069/5000000000000:ℚ),(32725369073/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(6699218750001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6699218750001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p445_tree : ScopedClippedTree 168 25 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065512791722579068749210927171259528632485083559066196603956442391967585394588322368245138404229696571031800765112079198658163126651208480667199609459430312195364446015382315559991711862264069073662805448095602388981605904494390520918362880528513 (-882689251370603431251/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1913703551059810455735996617039125283964891114262585187015884119642954217223794019068442522101239984950186306414423546006811691181176270486031083835862726771171156791191289175830625739311336018083550398557063197977014392805588161686862338617245952 (-35561735116924579581/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1920728747062682612808898714341151447815413632454182033504658298699018482325355384830022218508187107875358239985048699541324031456100278434033452560453245704083752607844322488196458082660939708806218636129265868823197491697901636772250470474432768 (-1770753937851482843163/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2101113644692282343775664511345618318319009866265123504876094767556090275054083743119804884094078087017937967657505692635546172199385527073306743683066199204913167403389553925901010152490069055595055097066340709915185355595607231272140952843895045 (-355506123579637666209/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2605660209030492208891710773754011787639796902660717525170215764936193830900566108568079012825150340290250979041057298280708727512073996819272126377309328552080517406589689315347396969813332508462977212953313084403725597214403225754968709421072515 (-354570647069479543293/100000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1814849794294533033871156039474054957313343112516252512766511885489675888176240296971856519645273462874427836527283739226209554754420900017623071732615730050722665056168070789807889430207992798516797383017387023176160665254391430816673264117547269 (-889074879559591285137/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1961900636600881779594868726026790849471770648271554387649002601451394244145588079598464966283398390896785882331091773674441781241457096090957456412694611535597254961067243547575324488645018877620376892763157465374450980989461302442114685216768266 (-177436550588311713231/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1662070788980232653793704533281900115334857473688041509465475885085538073486947016209350076530616154104097746147429226957879756627056748773536890536702593291711839500700526795163599791393559095861652223161773994831377191303880228065092498233303309 (-1775977696737818546187/500000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1533194713981815800284897779257901257074936923699722957362214723054298130543976016107828286815854443399759179928338779889323052514237261411621862803057546964776098735085072839812379801276349671486091268546628427622762499416725119744872301612204294 (-444842254956146454141/125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2460215602841457059656732060140554715279439328516592369205027006597853029202018930603235078867387624982867269909895183801644016052788097054274445828604560220440929956230823704636116325723399328563172777647681213526791141475281059341090710979842304 (-1779575899125341416053/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1277994616274510337929772284781642670192766861890097434797227362369659330032652672299170474330995439679901634430217910176197101955452950063809117801690898928179444442867847607057555636166733464313919881198641712934842733963623160656748582533357824 (-444159045740772693531/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1864150227848795161644831661857983582916135757557003561181119930808631837790317350435605420934811769898660834838773641408165733775319961237761713180179379075074249776497654447752996268448979861443616856953055532566458640858824119095276378629447936 (-887096684042358517947/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2096859451484104683031595616887740868213991902947737255352616427259147226101091605459099431407177555657843357837090107018339813045075886622244565479939266997448244335584884654043282707014598197995089132296414165961104304699902388017182900813639936 (-1773406146921381394959/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1758875121090791628853914664323730042655549998958974854213137606198764214478300276910586645915427359757470538393791863357528591541155801575678381081158126877134788579818086360411492825168822576248235527304486022581769632295862408843766203079266560 (-355047710246942507601/100000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1331659004805778479126459533628999994859106782306884081960369699996380584145242604511474879973717165622179739286067070399932724775683115395727477331065484489368161482397253121439171337146396952554383530595772144980179597302683080604360680474673413 (-444765849542883623979/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1338594234707669543422797040989412287261430118647080266788899198969610950584873414260695975997450610420950829234832874234118298017710490575732817410292635920293631509044193056925268686525605901259069250256923567453216018764628725687766868378595589 (-444927680120678351973/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2160401487567360815080059253068129480395992394257636333133913626824691206371787423856929200341549288364416011833620574230988781569044594505063050417141908110998250089281078916982764236115298825279553485739087636622180536430812098730938792761159954 (-110943756204269075013/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1664675039320242713561160636008206051284548239914204681663146294167630223592264525248540269621242917148752594273176519397111117271886027400424322757347671016398464068949522404886456145897936812854036554722535520632564287759475342443066225302425876 (-1773594566460199628091/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1735428142308687434396478652312640150805130243433011851457622897109844992259679867319037682119451580404267216656209353363412619404289214292605859833871846448810920456458195892942206666101495891324430706586550437756463795322663087503334828088361222 (-442705588316209190013/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 661314397442384188271252545030405735004859356976659134702995957451968920849756861539428730156479685906547910935470763464956052652421611491909561542808010367894587621656978935257029245598050470691803265203059080929414932983715974048860565648367877 (-35581959414035298897/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1017969897561839313858509666407969940719827957247605679251716480414228109231547602439842688885467503218729346799318927382890875865991950579045140349225921896435685453119108413664895481249045539742624339838113867756243738980526549561593838663909637 (-1775433362707991104359/500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 true
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-563889795599/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1381217485309206350807018900162659894435125911516489875356246055721066048016935239627898075555901069549411014931676039342916919134844842529171474204404322155493746152869820386745185045514170827742204303582926230204524964805401465409433645677756694 (-444441092568160229313/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1488812357822704724805218890018720579890060323177127743062380255238550566929196276962759467848307563850163166784224668725820585395380770661603860601184962697258413549425703945916749269180149951875867880294019388124817598607909190010186516660572438 (-44410298024289517359/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 803810855656419058480641723954466371464409111385012816811675968800081689048300414418978762034332464481596049869848987736765267610356242747889490393088452018786342968210922959526740058174098666326264819932465927776196853469070249173078717780082966 (-70961755159127197719/20000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1707895988856120970098049059468333749884730420196457483678157687786518628062771433949091954754220487642481389880298974633022413112770032526396596995533639422716902924817509274640193477077294576390949718151585987124226113037862261065327395361255702 (-889317260052516605901/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1936894514303/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 822949359425352830337242148695356318009153510234334946914816558292369386437764190332166733620094600949405514356715421490499675058779277270571021191366029264066943743333466780167466712829230662457366466988935632328959588397716343550043382387020054 (-1777670463678100513953/500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-75868898223/78125000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 718468241276558926428128866477178629091587722931486640420562971040148175936097238781331245632486579057339387316404841987390165029993643585762922873726818657319305223532046891955606506528537343685557947591084827507888114778656040265215350230053142 (-355235420134778042607/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 936192847618373060680045497630576294914453933955986566861013915594083546464977120872225753599680627388034317781945128243608331177841761536168005787116520923958199210447140664948824897113678809447159603557391444409771785813732104829207134818918678 (-110978296965881414181/31250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 290752987645540007384080663839749282680842082691251407109812700614243107143706198482104771812652593543866156825576761921094551548027822159943947829371623930339472452141218561789415333680911818404317053360007678785101924596659870476650915984638230 (-110748764182823664153/31250000000000000000:ℚ) true))))

private theorem p445_cap_checked : ∀ j,ClippedCapPowers.Valid (p445_model.capPower j) (p445_model.caps j) (3:ℚ) := by
  decide +kernel

private def p445_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤168) (j : Fin n) :
    Fin 168 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p445_supportThrough32 : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_supportThrough64 : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_supportThrough96 : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_supportThrough128 : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_supportThrough160 : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p445_model.core.support (p445_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_supportThrough168 : ∀ j : Fin 8,((p445_model.core.support (p445_supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 8,((p445_model.core.support (p445_supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p445_support_checked : ∀ j,((p445_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p445_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p445_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p445_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p445_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p445_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p445_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : p445_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p445_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : p445_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := p445_supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h168 : j.val<168
  · let offset : Fin 8 := ⟨j.val-160,by omega⟩
    have atIndex : p445_supportIndex 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := p445_supportThrough168 offset
    rwa [atIndex] at valid
  omega

private def p445_packedTree0 : ScopedClippedTree 168 25 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3065512791722579068749210927171259528632485083559066196603956442391967585394588322368245138404229696571031800765112079198658163126651208480667199609459430312195364446015382315559991711862264069073662805448095602388981605904494390520918362880528513 (-882689251370603431251/250000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1913703551059810455735996617039125283964891114262585187015884119642954217223794019068442522101239984950186306414423546006811691181176270486031083835862726771171156791191289175830625739311336018083550398557063197977014392805588161686862338617245952 (-35561735116924579581/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1920728747062682612808898714341151447815413632454182033504658298699018482325355384830022218508187107875358239985048699541324031456100278434033452560453245704083752607844322488196458082660939708806218636129265868823197491697901636772250470474432768 (-1770753937851482843163/500000000000000000000:ℚ) true)))

private theorem p445_packedTree0OK : p445_packedTree0.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def p445_packedTree1 : ScopedClippedTree 168 25 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2101113644692282343775664511345618318319009866265123504876094767556090275054083743119804884094078087017937967657505692635546172199385527073306743683066199204913167403389553925901010152490069055595055097066340709915185355595607231272140952843895045 (-355506123579637666209/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2605660209030492208891710773754011787639796902660717525170215764936193830900566108568079012825150340290250979041057298280708727512073996819272126377309328552080517406589689315347396969813332508462977212953313084403725597214403225754968709421072515 (-354570647069479543293/100000000000000000000:ℚ) true))

private theorem p445_packedTree1OK : p445_packedTree1.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def p445_packedTree2 : ScopedClippedTree 168 25 :=
  .split 1 true
  (.split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1814849794294533033871156039474054957313343112516252512766511885489675888176240296971856519645273462874427836527283739226209554754420900017623071732615730050722665056168070789807889430207992798516797383017387023176160665254391430816673264117547269 (-889074879559591285137/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1961900636600881779594868726026790849471770648271554387649002601451394244145588079598464966283398390896785882331091773674441781241457096090957456412694611535597254961067243547575324488645018877620376892763157465374450980989461302442114685216768266 (-177436550588311713231/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1662070788980232653793704533281900115334857473688041509465475885085538073486947016209350076530616154104097746147429226957879756627056748773536890536702593291711839500700526795163599791393559095861652223161773994831377191303880228065092498233303309 (-1775977696737818546187/500000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1533194713981815800284897779257901257074936923699722957362214723054298130543976016107828286815854443399759179928338779889323052514237261411621862803057546964776098735085072839812379801276349671486091268546628427622762499416725119744872301612204294 (-444842254956146454141/125000000000000000000:ℚ) true))

private theorem p445_packedTree2OK : p445_packedTree2.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def p445_packedTree3 : ScopedClippedTree 168 25 :=
  .split 2 false p445_packedTree1 p445_packedTree2

private theorem p445_packedTree3OK : p445_packedTree3.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree1OK,p445_packedTree2OK⟩

private def p445_packedTree4 : ScopedClippedTree 168 25 :=
  .split 0 false p445_packedTree0 p445_packedTree3

private theorem p445_packedTree4OK : p445_packedTree4.check p445_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree0OK,p445_packedTree3OK⟩

private def p445_packedTree5 : ScopedClippedTree 168 25 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2460215602841457059656732060140554715279439328516592369205027006597853029202018930603235078867387624982867269909895183801644016052788097054274445828604560220440929956230823704636116325723399328563172777647681213526791141475281059341090710979842304 (-1779575899125341416053/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1277994616274510337929772284781642670192766861890097434797227362369659330032652672299170474330995439679901634430217910176197101955452950063809117801690898928179444442867847607057555636166733464313919881198641712934842733963623160656748582533357824 (-444159045740772693531/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1864150227848795161644831661857983582916135757557003561181119930808631837790317350435605420934811769898660834838773641408165733775319961237761713180179379075074249776497654447752996268448979861443616856953055532566458640858824119095276378629447936 (-887096684042358517947/250000000000000000000:ℚ) true)))

private theorem p445_packedTree5OK : p445_packedTree5.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def p445_packedTree6 : ScopedClippedTree 168 25 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2096859451484104683031595616887740868213991902947737255352616427259147226101091605459099431407177555657843357837090107018339813045075886622244565479939266997448244335584884654043282707014598197995089132296414165961104304699902388017182900813639936 (-1773406146921381394959/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1758875121090791628853914664323730042655549998958974854213137606198764214478300276910586645915427359757470538393791863357528591541155801575678381081158126877134788579818086360411492825168822576248235527304486022581769632295862408843766203079266560 (-355047710246942507601/100000000000000000000:ℚ) true))

private theorem p445_packedTree6OK : p445_packedTree6.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def p445_packedTree7 : ScopedClippedTree 168 25 :=
  .split 2 true p445_packedTree5 p445_packedTree6

private theorem p445_packedTree7OK : p445_packedTree7.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree5OK,p445_packedTree6OK⟩

private def p445_packedTree8 : ScopedClippedTree 168 25 :=
  .split 2 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1331659004805778479126459533628999994859106782306884081960369699996380584145242604511474879973717165622179739286067070399932724775683115395727477331065484489368161482397253121439171337146396952554383530595772144980179597302683080604360680474673413 (-444765849542883623979/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1338594234707669543422797040989412287261430118647080266788899198969610950584873414260695975997450610420950829234832874234118298017710490575732817410292635920293631509044193056925268686525605901259069250256923567453216018764628725687766868378595589 (-444927680120678351973/125000000000000000000:ℚ) true))

private theorem p445_packedTree8OK : p445_packedTree8.check p445_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def p445_packedTree9 : ScopedClippedTree 168 25 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2160401487567360815080059253068129480395992394257636333133913626824691206371787423856929200341549288364416011833620574230988781569044594505063050417141908110998250089281078916982764236115298825279553485739087636622180536430812098730938792761159954 (-110943756204269075013/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1664675039320242713561160636008206051284548239914204681663146294167630223592264525248540269621242917148752594273176519397111117271886027400424322757347671016398464068949522404886456145897936812854036554722535520632564287759475342443066225302425876 (-1773594566460199628091/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1735428142308687434396478652312640150805130243433011851457622897109844992259679867319037682119451580404267216656209353363412619404289214292605859833871846448810920456458195892942206666101495891324430706586550437756463795322663087503334828088361222 (-442705588316209190013/125000000000000000000:ℚ) true))

private theorem p445_packedTree9OK : p445_packedTree9.check p445_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p445_packedTree10 : ScopedClippedTree 168 25 :=
  .split 1 true p445_packedTree8 p445_packedTree9

private theorem p445_packedTree10OK : p445_packedTree10.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree8OK,p445_packedTree9OK⟩

private def p445_packedTree11 : ScopedClippedTree 168 25 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 661314397442384188271252545030405735004859356976659134702995957451968920849756861539428730156479685906547910935470763464956052652421611491909561542808010367894587621656978935257029245598050470691803265203059080929414932983715974048860565648367877 (-35581959414035298897/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1017969897561839313858509666407969940719827957247605679251716480414228109231547602439842688885467503218729346799318927382890875865991950579045140349225921896435685453119108413664895481249045539742624339838113867756243738980526549561593838663909637 (-1775433362707991104359/500000000000000000000:ℚ) true))

private theorem p445_packedTree11OK : p445_packedTree11.check p445_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def p445_packedTree12 : ScopedClippedTree 168 25 :=
  .split 2 false p445_packedTree10 p445_packedTree11

private theorem p445_packedTree12OK : p445_packedTree12.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree10OK,p445_packedTree11OK⟩

private def p445_packedTree13 : ScopedClippedTree 168 25 :=
  .split 0 false p445_packedTree7 p445_packedTree12

private theorem p445_packedTree13OK : p445_packedTree13.check p445_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree7OK,p445_packedTree12OK⟩

private def p445_packedTree14 : ScopedClippedTree 168 25 :=
  .split 1 false p445_packedTree4 p445_packedTree13

private theorem p445_packedTree14OK : p445_packedTree14.check p445_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree4OK,p445_packedTree13OK⟩

private def p445_packedTree15 : ScopedClippedTree 168 25 :=
  .split 1 true
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-563889795599/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1381217485309206350807018900162659894435125911516489875356246055721066048016935239627898075555901069549411014931676039342916919134844842529171474204404322155493746152869820386745185045514170827742204303582926230204524964805401465409433645677756694 (-444441092568160229313/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1488812357822704724805218890018720579890060323177127743062380255238550566929196276962759467848307563850163166784224668725820585395380770661603860601184962697258413549425703945916749269180149951875867880294019388124817598607909190010186516660572438 (-44410298024289517359/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 803810855656419058480641723954466371464409111385012816811675968800081689048300414418978762034332464481596049869848987736765267610356242747889490393088452018786342968210922959526740058174098666326264819932465927776196853469070249173078717780082966 (-70961755159127197719/20000000000000000000:ℚ) true)))

private theorem p445_packedTree15OK : p445_packedTree15.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def p445_packedTree16 : ScopedClippedTree 168 25 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1707895988856120970098049059468333749884730420196457483678157687786518628062771433949091954754220487642481389880298974633022413112770032526396596995533639422716902924817509274640193477077294576390949718151585987124226113037862261065327395361255702 (-889317260052516605901/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1936894514303/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 822949359425352830337242148695356318009153510234334946914816558292369386437764190332166733620094600949405514356715421490499675058779277270571021191366029264066943743333466780167466712829230662457366466988935632328959588397716343550043382387020054 (-1777670463678100513953/500000000000000000000:ℚ) true))

private theorem p445_packedTree16OK : p445_packedTree16.check p445_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def p445_packedTree17 : ScopedClippedTree 168 25 :=
  .split 2 true p445_packedTree15 p445_packedTree16

private theorem p445_packedTree17OK : p445_packedTree17.check p445_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree15OK,p445_packedTree16OK⟩

private def p445_packedTree18 : ScopedClippedTree 168 25 :=
  .split 2 false
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-75868898223/78125000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 718468241276558926428128866477178629091587722931486640420562971040148175936097238781331245632486579057339387316404841987390165029993643585762922873726818657319305223532046891955606506528537343685557947591084827507888114778656040265215350230053142 (-355235420134778042607/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 936192847618373060680045497630576294914453933955986566861013915594083546464977120872225753599680627388034317781945128243608331177841761536168005787116520923958199210447140664948824897113678809447159603557391444409771785813732104829207134818918678 (-110978296965881414181/31250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 290752987645540007384080663839749282680842082691251407109812700614243107143706198482104771812652593543866156825576761921094551548027822159943947829371623930339472452141218561789415333680911818404317053360007678785101924596659870476650915984638230 (-110748764182823664153/31250000000000000000:ℚ) true))

private theorem p445_packedTree18OK : p445_packedTree18.check p445_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def p445_packedTree19 : ScopedClippedTree 168 25 :=
  .split 1 false p445_packedTree17 p445_packedTree18

private theorem p445_packedTree19OK : p445_packedTree19.check p445_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree17OK,p445_packedTree18OK⟩

private def p445_packedTree20 : ScopedClippedTree 168 25 :=
  .split 0 true p445_packedTree14 p445_packedTree19

private theorem p445_packedTree20OK : p445_packedTree20.check p445_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p445_packedTree14OK,p445_packedTree19OK⟩

private theorem p445_tree_checked : p445_tree.check p445_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show p445_tree=p445_packedTree20 from rfl]
  exact p445_packedTree20OK

private theorem p445_numeric300PositiveNoncyclic3d1To301d100SharedTbfgjdkGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p445_model.core.parameters p X p445_model.core.orders p445_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p445_model.core.signs i (p445_model.core.orders i 0))
    (bank : p445_tree.BanksSound p445_model p X (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false))
    (ranges : (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X p445_model.core.orders p445_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p445_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p445_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p445_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p445_cap_checked,fun j => Fin.elim0 j⟩ ranges p445_tree bank p445_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100SharedTbfgjdkGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p445_model.core.parameters.k:ℝ) (p445_model.core.parameters.A:ℝ)
      (p445_model.core.parameters.d:ℝ) (pairOrbitRow P) p445_model.core.orders p445_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains (pairOrbitRow P) p445_model.core.orders p445_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p445_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p445_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p445_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p445_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p445_model.core.parameters.firstTail:ℝ)+(p445_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p445_model.core.signs i (p445_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p445_numeric300PositiveNoncyclic3d1To301d100SharedTbfgjdkGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
  · constructor
    · constructor
      · constructor
        · intro region
          simp only [RatioRanges.Contains] at region
          have pair0 (r : Fin 3) : (![(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(7841564846569/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (115649347537/2000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 1) := by
            fin_cases r
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
              have ranges := region 0
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 0).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 0).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 0).loS=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 0).hiS=(1:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect2 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 1
              rw [show e 1=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 0 1≤0 else 0≤P 0 1 := by
                simpa only [show p445_model.core.signs 0 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 0 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
              have ranges := region 1
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 1).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 1).hiM=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 1).loS=(0:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 1).hiS=(1/4:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (3/4 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (0 : ℝ) (1/4 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect5 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 0
              rw [show e 0=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 1 1≤0 else 0≤P 1 1 := by
                simpa only [show p445_model.core.signs 1 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 1 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
              have ranges := region 2
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 2).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 2).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 2).loS=(0:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) 2).hiS=(1/4:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (0 : ℝ) (1/4 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect6 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 2
              rw [show e 2=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 2 1≤0 else 0≤P 2 1 := by
                simpa only [show p445_model.core.signs 2 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 2 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
          have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 1 hα hβ pair0
          have level0 : (⟨(-739773459549/5000000000000:ℚ), (2032926078751/2500000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 1) :=
            RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
          have endpoint0 : signedCoordinatePower (1/(p-1)) (2032926078751/2500000000000 : ℝ)≤(563889795599/625000000000 : ℝ) := by
            rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(2032926078751/2500000000000 : ℝ))]
            exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(2032926078751/2500000000000 : ℝ)) (by norm_num : (2032926078751/2500000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2032926078751/2500000000000:ℚ)) (y:=(563889795599/625000000000:ℚ)) (p:=(100/201:ℚ)) ⟨2032926078751, 1250000000000, -1⟩ ⟨563889795599, 312500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
          have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 1
            (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-563889795599/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-563889795599/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 1-(fun t => (563889795599/625000000000:ℚ)*rowForm 0 t)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · intro region
          simp only [RatioRanges.Contains] at region
          have pair0 (r : Fin 3) : (![(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval),(⟨(377180760041/625000000000:ℚ), (7862556546369/10000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 2) := by
            fin_cases r
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
              have ranges := region 0
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 0).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 0).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 0).loS=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 0).hiS=(1:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect2 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 2
              rw [show e 2=2 by rw [he]; rfl] at magnitude
              have orientation : if false then P 0 2≤0 else 0≤P 0 2 := by
                simpa only [show p445_model.core.signs 0 2=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 0 2
              exact pairMinimumGradient_contains_from_magnitude hp 2 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
              have ranges := region 1
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 1).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 1).hiM=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 1).loS=(0:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 1).hiS=(1/2:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (3/4 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect3 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 2
              rw [show e 2=2 by rw [he]; rfl] at magnitude
              have orientation : if false then P 1 2≤0 else 0≤P 1 2 := by
                simpa only [show p445_model.core.signs 1 2=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 1 2
              exact pairMinimumGradient_contains_from_magnitude hp 2 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
              have ranges := region 2
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 2).loM=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 2).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 2).loS=(1/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (1/4 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect4 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 0
              rw [show e 0=2 by rw [he]; rfl] at magnitude
              have orientation : if false then P 2 2≤0 else 0≤P 2 2 := by
                simpa only [show p445_model.core.signs 2 2=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 2 2
              exact pairMinimumGradient_contains_from_magnitude hp 2 false orientation magnitude
          have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 2 hα hβ pair0
          have level0 : (⟨(-3080516667979/10000000000000:ℚ), (9375894387413/10000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 2) :=
            RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
          have endpoint0 : signedCoordinatePower (1/(p-1)) (9375894387413/10000000000000 : ℝ)≤(1936894514303/2000000000000 : ℝ) := by
            rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(9375894387413/10000000000000 : ℝ))]
            exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(9375894387413/10000000000000 : ℝ)) (by norm_num : (9375894387413/10000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(9375894387413/10000000000000:ℚ)) (y:=(1936894514303/2000000000000:ℚ)) (p:=(100/201:ℚ)) ⟨9375894387413, 5000000000000, -1⟩ ⟨1936894514303, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
          have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 2
            (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1936894514303/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1936894514303/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 2-(fun t => (1936894514303/2000000000000:ℚ)*rowForm 0 t)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
    · constructor
      · constructor
        · intro region
          simp only [RatioRanges.Contains] at region
          have pair0 (r : Fin 3) : (![(⟨(2686593123149/10000000000000:ℚ), (749037476263/1000000000000:ℚ)⟩ : RatInterval),(⟨(48846731287/78125000000:ℚ), (7919121618473/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 1) := by
            fin_cases r
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
              have ranges := region 0
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 0).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 0).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 0).loS=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 0).hiS=(1:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect2 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 1
              rw [show e 1=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 0 1≤0 else 0≤P 0 1 := by
                simpa only [show p445_model.core.signs 0 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 0 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
              have ranges := region 1
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 1).loM=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 1).hiM=(1:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 1).loS=(0:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 1).hiS=(1/4:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (0 : ℝ) (1/4 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect0 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 0
              rw [show e 0=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 1 1≤0 else 0≤P 1 1 := by
                simpa only [show p445_model.core.signs 1 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 1 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
            · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
              have ranges := region 2
              rw [show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 2).loM=(1/2:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 2).hiM=(3/4:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 2).loS=(0:ℚ) by decide +kernel,
                show ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
              simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
              have m := bracket 1 (1/2 : ℝ) (3/4 : ℝ) ranges.1 ranges.2.1
              have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
              have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect3 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 2
              rw [show e 2=1 by rw [he]; rfl] at magnitude
              have orientation : if false then P 2 1≤0 else 0≤P 2 1 := by
                simpa only [show p445_model.core.signs 2 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                  orderedOrbit_pair_orientation ordered 2 1
              exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
          have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 1 hα hβ pair0
          have level0 : (⟨(-180486874523/625000000000:ℚ), (9428014270957/10000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 1) :=
            RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
          have endpoint0 : signedCoordinatePower (1/(p-1)) (9428014270957/10000000000000 : ℝ)≤(75868898223/78125000000 : ℝ) := by
            rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(9428014270957/10000000000000 : ℝ))]
            exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(9428014270957/10000000000000 : ℝ)) (by norm_num : (9428014270957/10000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(9428014270957/10000000000000:ℚ)) (y:=(75868898223/78125000000:ℚ)) (p:=(100/201:ℚ)) ⟨9428014270957, 5000000000000, -1⟩ ⟨75868898223, 39062500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
          have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 1
            (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-75868898223/78125000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-75868898223/78125000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 1-(fun t => (75868898223/78125000000:ℚ)*rowForm 0 t)) := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
            dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p446_supportWords : Array ℕ := #[613509469565265291719227620138014348220679676385469404757939068520696716646665320344068236957603475614599789490678959240524840060106281485427925494922122005614186101224459433876513137615135282893943432217046260827977177676605705168494687485353647579112294664812230509741763129076002218510389680726795983479447951435294965837406153625356375852530974932383531517280018689978470826864493957311199215465570471674334048,
  1054026697541613591311173072625551918131063211025616661149538231116544430757452583475464201223868983010731045518545305994996291424526123263045217874300448933614130906099234464760138358608604012968068569037520255887669623736392462092711765958070883368141597325360958474651749474246822809455419193871895711709821077202007494333029382002026977898657546623044232488914002408686504950514637628321144914507712986793494341,
  287886920821953140460874991816658232787995227591926438259805302731370857422289999784494262240540043540454611281447211361259487698748971974188694460498548095470828825287754745789318235666765809933281701056979691481553483809309730854630013306401663219658128257050053238375789149429299876]

private def p446_model : ClippedChartReplay 64 43 12 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p446_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(47928875693/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3970467327339/5000000000000:ℚ),(2183587877069/5000000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p446_tree : ScopedClippedTree 43 12 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2295552112053254859171794959937039416162446486724328959063344658480556373497418226270560506269317464658344610204912141878157656618300854992996381064690144278109333930610924663352597605088670669957309775657028497157708525171480573768361385076326656 (-177634404158460219/50000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2260401778158054021766204652590926471980952926377804900800161583162691827356007393891557318266083113036754137850889420728882387241984342561241445625386608293775703843359297584271003808656682936006536979273473898073570666635882029244087625128476931 (-888760331166562407/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1495834923085507841175202756966119466970776025403201994167960801177492412249423854899844287452970374603048254715062079457997979681039034627680022492988390550522566269786278254801438721427456378328705089500152025015503902136475204692046749013139718 (-1774864293417604564371/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1639314132020450994537267969135926545120918106088484728169203886357418746589798040081569154141209146415551984411476177593327296874540918334026574805947730154093215615530172463928733402706243199503504031803762817152606485326189250842588996571947271 (-221769318470716867101/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 932368715294185213264894792936193037252211764533784873952283340192802154067388939179118664377323658416519150481023237790200436428383475070474194655072707409568298191435956274613518193332161522028386051554311331501780467131181326546226970358579462 (-441150351509104347/125000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1409982049319943965489976409947638172378521998949287355820726115065366347126221978872475911921460505141586604217563176097945814420936814028970786505464281483884072052455477889965661805331424438754428613309831800770095505375340850398884524360335624 (-442928304609785021397/125000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1039420561382305939697230057127973832152552009352391624632911082274722304035471183047073757520867796145976981448614482383370040389992246882068924818910521786713035332866003702528123315630271503709240036882340230357037548821102305857149457597858056 (-173797900261936947/50000000000000000:ℚ) true)))

private theorem p446_cap_checked : ∀ j,ClippedCapPowers.Valid (p446_model.capPower j) (p446_model.caps j) (3:ℚ) := by
  decide +kernel

private def p446_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤43) (j : Fin n) :
    Fin 43 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p446_supportThrough32 : ∀ j : Fin 32,((p446_model.core.support (p446_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p446_model.core.support (p446_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p446_supportThrough43 : ∀ j : Fin 11,((p446_model.core.support (p446_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 11,((p446_model.core.support (p446_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p446_support_checked : ∀ j,((p446_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p446_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p446_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h43 : j.val<43
  · let offset : Fin 11 := ⟨j.val-32,by omega⟩
    have atIndex : p446_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p446_supportThrough43 offset
    rwa [atIndex] at valid
  omega

private def p446_packedTree0 : ScopedClippedTree 43 12 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2295552112053254859171794959937039416162446486724328959063344658480556373497418226270560506269317464658344610204912141878157656618300854992996381064690144278109333930610924663352597605088670669957309775657028497157708525171480573768361385076326656 (-177634404158460219/50000000000000000:ℚ) true)

private theorem p446_packedTree0OK : p446_packedTree0.check p446_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def p446_packedTree1 : ScopedClippedTree 43 12 :=
  .split 2 false
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2260401778158054021766204652590926471980952926377804900800161583162691827356007393891557318266083113036754137850889420728882387241984342561241445625386608293775703843359297584271003808656682936006536979273473898073570666635882029244087625128476931 (-888760331166562407/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1495834923085507841175202756966119466970776025403201994167960801177492412249423854899844287452970374603048254715062079457997979681039034627680022492988390550522566269786278254801438721427456378328705089500152025015503902136475204692046749013139718 (-1774864293417604564371/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1639314132020450994537267969135926545120918106088484728169203886357418746589798040081569154141209146415551984411476177593327296874540918334026574805947730154093215615530172463928733402706243199503504031803762817152606485326189250842588996571947271 (-221769318470716867101/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 932368715294185213264894792936193037252211764533784873952283340192802154067388939179118664377323658416519150481023237790200436428383475070474194655072707409568298191435956274613518193332161522028386051554311331501780467131181326546226970358579462 (-441150351509104347/125000000000000000:ℚ) true)))

private theorem p446_packedTree1OK : p446_packedTree1.check p446_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def p446_packedTree2 : ScopedClippedTree 43 12 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1409982049319943965489976409947638172378521998949287355820726115065366347126221978872475911921460505141586604217563176097945814420936814028970786505464281483884072052455477889965661805331424438754428613309831800770095505375340850398884524360335624 (-442928304609785021397/125000000000000000000:ℚ) true)

private theorem p446_packedTree2OK : p446_packedTree2.check p446_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p446_packedTree3 : ScopedClippedTree 43 12 :=
  .split 1 true p446_packedTree1 p446_packedTree2

private theorem p446_packedTree3OK : p446_packedTree3.check p446_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p446_packedTree1OK,p446_packedTree2OK⟩

private def p446_packedTree4 : ScopedClippedTree 43 12 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1039420561382305939697230057127973832152552009352391624632911082274722304035471183047073757520867796145976981448614482383370040389992246882068924818910521786713035332866003702528123315630271503709240036882340230357037548821102305857149457597858056 (-173797900261936947/50000000000000000:ℚ) true)

private theorem p446_packedTree4OK : p446_packedTree4.check p446_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def p446_packedTree5 : ScopedClippedTree 43 12 :=
  .split 2 true p446_packedTree3 p446_packedTree4

private theorem p446_packedTree5OK : p446_packedTree5.check p446_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p446_packedTree3OK,p446_packedTree4OK⟩

private def p446_packedTree6 : ScopedClippedTree 43 12 :=
  .split 0 false p446_packedTree0 p446_packedTree5

private theorem p446_packedTree6OK : p446_packedTree6.check p446_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p446_packedTree0OK,p446_packedTree5OK⟩

private theorem p446_tree_checked : p446_tree.check p446_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show p446_tree=p446_packedTree6 from rfl]
  exact p446_packedTree6OK

private theorem p446_numeric300PositiveNoncyclic3d1To301d100SharedTbfgjdlGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p446_model.core.parameters p X p446_model.core.orders p446_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p446_model.core.signs i (p446_model.core.orders i 0))
    (bank : p446_tree.BanksSound p446_model p X (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true))
    (ranges : (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X p446_model.core.orders p446_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p446_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p446_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p446_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p446_cap_checked,fun j => Fin.elim0 j⟩ ranges p446_tree bank p446_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100SharedTbfgjdlGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p446_model.core.parameters.k:ℝ) (p446_model.core.parameters.A:ℝ)
      (p446_model.core.parameters.d:ℝ) (pairOrbitRow P) p446_model.core.orders p446_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains (pairOrbitRow P) p446_model.core.orders p446_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p446_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p446_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p446_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p446_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p446_model.core.parameters.firstTail:ℝ)+(p446_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p446_model.core.signs i (p446_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p446_numeric300PositiveNoncyclic3d1To301d100SharedTbfgjdlGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect8Lower : (10396410352643/10000000000000 : ℝ) ≤ lpNorm (301/100 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(301/100 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (38792675603/312500000000 : ℝ) ≤ (1/2 : ℝ)^(301/100 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(38792675603/312500000000:ℚ)) (p:=(301/100:ℚ)) ⟨1, 1, -1⟩ ⟨38792675603, 19531250000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (351292675603/312500000000 : ℝ) ≤ (1 : ℝ)^(301/100 : ℝ) + (0 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (10396410352643/10000000000000 : ℝ) ≤ (351292675603/312500000000 : ℝ)^(100/301 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(351292675603/312500000000:ℚ)) (y:=(10396410352643/10000000000000:ℚ)) (p:=(100/301:ℚ)) ⟨351292675603, 312500000000, 0⟩ ⟨10396410352643, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (0 : ℝ)^(301/100 : ℝ) + (1/2 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(351292675603/312500000000 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect8Upper : lpNorm (3 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (10772173450161/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(3 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have h2 : (1/2 : ℝ)^(3 : ℝ) ≤ (1250000000001/10000000000000 : ℝ) := (by rw [← show ((3:ℕ):ℝ)=(3:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have mass : (1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) ≤ (12500000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (12500000000003/10000000000000 : ℝ)^(1/3 : ℝ) ≤ (10772173450161/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(12500000000003/10000000000000:ℚ)) (y:=(10772173450161/10000000000000:ℚ)) (p:=(1/3:ℚ)) ⟨12500000000003, 10000000000000, 0⟩ ⟨10772173450161, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (3 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ))^(1/3 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ) + (1/2 : ℝ)^(3 : ℝ)) mass (by norm_num : 0≤(1/3 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect8 {p : ℝ} (ha : (3 : ℝ)≤p) (hb : p≤(301/100 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1/2 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (10396410352643/10000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(10772173450161/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(3 : ℝ)) (b:=(301/100 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h1.1
      · change |(1/2 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect8Lower.trans bracket.1,bracket.2.trans pairNormRect8Upper⟩

theorem pairGradient300PositiveNoncyclic3d1To301d100SharedRect8 {p : ℝ} (band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1/2 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(8611331167337/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval),(⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (3 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(301/100 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1/2 : ℝ) (1 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(10396410352643/10000000000000:ℚ), (10772173450161/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect8 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(2:ℚ), (201/100:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(8611331167337/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval),(⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(8611331167337/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/10772173450161:ℚ), (10000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(8611331167337/10000000000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (8611331167337/10000000000000 : ℝ)≤(10000000000000/10772173450161 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/10772173450161:ℚ)) (y:=(8611331167337/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨20000000000000, 10772173450161, -1⟩ ⟨8611331167337, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (10000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(9251947802949/10000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1/2 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/10772173450161:ℚ), (5000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2137962089501/10000000000000 : ℝ)≤(5000000000000/10772173450161 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/10772173450161:ℚ)) (y:=(2137962089501/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨20000000000000, 10772173450161, -2⟩ ⟨2137962089501, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(1156493475369/5000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/10772173450161:ℚ), (5000000000000/10396410352643:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2137962089501/10000000000000 : ℝ)≤(5000000000000/10772173450161 : ℝ)^(201/100 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/10772173450161:ℚ)) (y:=(2137962089501/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨20000000000000, 10772173450161, -2⟩ ⟨2137962089501, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/10396410352643 : ℝ)^(2 : ℝ)≤(1156493475369/5000000000000 : ℝ) from
            (by rw [← show ((2:ℕ):ℝ)=(2:ℝ) by norm_num,Real.rpow_natCast]; norm_num))
    refine ⟨power.1,?_⟩
    exact power.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p448_supportWords : Array ℕ := #[1141542802867386396592182887143920901966239072308544428499340022910192621167436340989181427131557989044654337642170260106277819669353994529505746180816550554156566951871265658381561444803807298294614280117851709051594574949110357139349139639688997062234377759911568919648017656860485170575387413757167688996242861017516710958605523035425949526209653860891582715840568981053361130884346021661729695159535625698136696,
  858340879436443600858493175600183979427198797474141488895893947733313698223195216810232110694104738879971143461760057294552966555030616542635252896441113297466951484064277122569259563493021776765343033492900642968090061970777591414118661619098966182517377454104142037465319836400113711860552046061216082131337499894513695817960639317187253509087347854190312197890450641702187835531180357424172104862956717129994362,
  963271264456032601081989719763851318328764806870977329626423073741435608622953802361253148664645043864270610641723130205111314957538914739863059337040114711198531024872990882773912275535047838007007272126811548765758620185432454766839655130116708918737740081520963003973702075424126340753428059913659550874934982333696220341376457115853165254312161063556430933410260288758523107398085352710189675834858246540754319,
  716619613603074708216306026231632831907504402297818587355683121321267313010267471418277011216594660987500238079998605839456971872957395169728229535506039679000306114768833874106094231581301653355395857138971270296374974317085853957588118534903519245263691347196643588184706026606222330086962931391308267107011161467503839364314085735099582479490340146211015045527711156523621277780360039800299957279140956871830319,
  1193714256049781895700956058616872309541029600674078358071337029622974096573518435841493753280984878505714872453278601371351783113083355563243256489933685097264732363593871278061328619317191000728432979993267399509199154302964710775254423503218649849706097636727598769383963137356085153709311821180950447829071837589954049108709029880432670664990781906046712500967790432228299430516340217279297110962941118876562448,
  878545539094179690801325415514371513194268092291113172659827196546548044900444338228539313493487954959791979574076012860059679683875857516578125971651091093536669383131521103300326193932527842480431601506425281330643218826590187293581030090685559458780521267204138736599234904786118642257804431632771656404430367098404547184323004630418031268594101865421537250714796242141720141614337514108831869403574820532817132,
  1134655508055689043894995947239305548484502498970120532517531835934639151351805098124491324602578830042487860796890370399491285597658969687796006052902555868576825021217561669540813994121355355514038472888048411876528558765481615720674404601360061721367855929546458801820686970300152964127171952429905166768069179912900417074741951907446220421035520311601058881782886891036841266475721332468463516985605781095190569,
  794340324516955000911706354430500787630363790688069310085729855407548940372684260072898706024810170255680249226296354306329938973687727924810176603568559387013159256867588940952941039244499397408386569984285829027591965211935354036910352764575022395760250082969449340598253438794869582867929691916475202843139458844879261117779387316226298742012760536289939655297263602743467165016731417095772259534541275705377463,
  1115153079613845957001941384122668604830363771348205997456773421569946824888277246804510023235462592906091317126749329129285086160871393488770537086958394386902222212195656038520406195529891222115374992626713501149565656666891002586299317879953629689112146081157957748615612722239607009721668008407701312745432938089238085058095666111309606429333849055938738081806855356330521717917278543393090775187233172619543780,
  10936182920625932885418494402570184426245233584888722791032680545246664329524136278507226726023460699881189399295797342814210999391897979262918771401751550346158431775455293671028262]

private def p448_model : ClippedChartReplay 64 151 23 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) p448_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8865886394799/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(40038613721/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6125338482173/10000000000000:ℚ),(645622715167/1250000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3607520690801/5000000000000:ℚ),(1346042279337/2500000000000:ℚ),(32725369073/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3521312425471/5000000000000:ℚ),(145880382319/312500000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3621241030709/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(224472085269/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(25189642481/40000000000:ℚ),(645622715167/1250000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3717114388807/5000000000000:ℚ),(645622715167/1250000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8711550119403/10000000000000:ℚ),(844434497929/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7792179692861/10000000000000:ℚ),(792989072797/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(145880382319/312500000000:ℚ),(15520036183/39062500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(942791009861/1250000000000:ℚ),(2084234503131/5000000000000:ℚ),(572805434071/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5781194206019/10000000000000:ℚ),(1463317568411/2500000000000:ℚ),(697007805853/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(47928875693/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2058008686203/2500000000000:ℚ),(2183587877069/5000000000000:ℚ),(32725369073/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3970467327339/5000000000000:ℚ),(2183587877069/5000000000000:ℚ),(323825459207/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩],![⟨(4218750000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(4218750000001/10000000000000:ℚ),(4218750000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p448_tree : ScopedClippedTree 151 23 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3065376488130675359222703466970724026417227704914933687318249661422601742172593489096780099180159947784805966985689145442643053100408102428461473124274203736022509213579614936121275354446508853711243776328512917594084787186368516742424978650956032 (-882650013689932509/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3088811224855031545164893902718673810978964019329061847371542788540688099519105795126602594251034981215237279191714619102985689049335277701201594272070394026341532612369729874220579671138687041760977543383653025847872755249071452804294414221312259 (-177879572286370281/50000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1131165251025672327240617884218489519108120269183788939189615958629967694688098878470435190565139238431788747956517113838912001080645200611615620245135491174036186910708944659992574963915430770361097342441941214823368900325555829548175929658704133 (-27720388484253220119/7812500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1605466874008251041189745027257764397321562279339711222131002492630838919084518055533154684461211884835375377411685551238893525088638323574697963292366015195483148822303238262577057559009248495730114907000669776021109704751817052326969770895081735 (-444344425236123366603/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1329490806143974174935929435922580819805300735302273746921138109297234803765158895284876581750201010098630644219913275228002882953894574589348360971886144947295661533240871866322989145476600844152954075994862910121532665794841785728990323629609225 (-889519055316135600849/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846126339064956926662766188831127599015086206993378401543774424501159307112263569639272001962473069376728754112456970514055437267909211998293878902758096551931200506760450432277070863161394125746507543273606000460434133482077150280634374531449088 (-43706729964666387/12500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2560816535669737216141480391519599281822051552965953830134070559231070910451112312039638575363732587978827803500161775546354132729328820015035544154408411281407749631065384754489208599919655358409541637202431178940369725272361628946706674389745931 (-885596256879627633/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2074033066889023456771232218722875684461217417655387698727888630593731594361943136242485632393159419602662603535134786212768077469404337610863943651061567411014044291132896675943276750411925363901531888730782674596202159188621467895424356546666625 (-3532024315786675167/1000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1840686631124471301123520757385389945642539898839892426737358773905198105155268091367145300033016764711853623608832977575305902691785381766107398688532380756589218812516985847296103154920944523387054293837856703377849367347449105644848979968393481 (-882583050672420205941/250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2873096451832239835648701778328825385278198959063481948247096547324930524912137935297654659913849267809399324795547371748956532793384696294469517334388618342801096240070452164217287549539791222719276750782088374073125049261148281365088747264016641 (-889315870746683859/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2631352094687309236237863437023817333738964648067906185311775571773762231536856652624038242867234831188790757504599006329061206644113509473585676230574222613311841288831225257911681299218412308611242706780250258300674286348473457018619194307022977 (-442847522749693137/125000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2538183627680935130980220829272393823294398856111450076688919498244313647612348606643676112040872209646363743541385578748398510592427298456437314111939116663609012266959063707790878536223195438266656039438281629243143657460342760003254689870491912 (-443472068333972997921/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1082050375810550188391889794672100706701409854681432000716179139334862422254419044158277346749697028931210954653798076111442353884464496529094955937943900937357055890144540449395078024144672009674150397622186982957759843830597518861754528663306506 (-27705563549886929529/7812500000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2075238466779354499160633328529879936534908062041370954737604862465486632796648379889751790397825009049189050923005071857066290488420033872197976943407907391029874491095339559238335694228314662333380129684476987680628007793671468533354058178494724 (-88633282566828628221/25000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2387861811732082095018428514508756844858936897866648760986209160534396358702016824893700277482545259723894490370445755282283834118602812620374499859238419035332721861821940310531653086926697253258533952437997797827332407731117913238977172774715649 (-110772223450857861/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1712467616017007328319632950460523068522645447157641723474042076296182272216225226619150221245062497206666054342518791156468030839857441348858631362172478848008441332582240432360227719048931324074664344894791878239034080418916368082833819575697681 (-886283676043325201253/250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 958495194001051813847237762992584769893698566287010815625411056990970149844801310610269620393595741963941228894591426842363493201477255993659163614830089200709125341651182331505574407959067342661294966588745880752216406876295702334962364142452996 (-882924967244244181467/250000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1563674416329960606319318000552072276741040658164910307596129933262158531621974484365433648493296329918237251779317285614138228049103939936802408106101338454146504157339344104571570419228818439672702148526422312627223575499425792515424740709368077 (-87922736197365581589/25000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2982514531401434607250924104673309607043944895830819150925946086824261076430137847992676409872324496864221707119499136917868592697941059922222896777662433222212095348132021231183054306047079661143836642703321642541209424877884637351434886996427008 (-868642415961808719/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2676286854167094584722502670577667833386206413418382728453135325551400942086405875244503180801812610153476534146480748582531912552270364599779469703302245663434625247506360419175032193528545664839036385307720276334672037103805234983883650081329282 (-1766033551718825529/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9833896125863/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2770778010395797477344426181100077012320778944663037611610270451005658493246803976985949316142505429458819933136760022775571903509214773629200378057045927009916964784240078392422583336828533957926232025652616024476930734949362448760052371980570900 (-3528515480296849380219/1000000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1789234200099722992161208465093200767830260053098566882663086741410112460776392413012154937935880917863158143210321539405224194864287973864287586471373602185693978620217887503583714787005864827468714767062453484973338783742047059585541852525744258 (-881891631006294057/250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2157853264176745517357972402710650791967926983608183782434871504038031705564203412490323182121897010453558085237900298433529225101831919783821655652229790828410378031662095152819659288013456105844896706333592658571431363145732668493752266419732748 (-442371752771282571/125000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2499273966226815899795911433519860770153774381328799646217720129498054084834009693766504065240196177630507888269841463539040969409207466867579501602469837909438192085566486469866990747046319530490252410721499370360709806404123447782925984114974850 (-441965597790202971/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2445712593309149605976954697341152457445495386090773181696035265242727374495727556867494314672163957887028006602837513324981809697320035169631297477510214173475104627218640830010990788452374304601643047800761207169697858648783046440412772011200642 (-6906851603010202767/1953125000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1796074723359122059165828819999124688370483600423983655809263903852758362404036695496654389618163175817755163473997827966704625900128546877497854264124842058494435529069406884225743579754273164427934252752786218020427386803659692836378386189017218 (-438414253977373813971/125000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1749568630650070420027159882879541715257406306826606559717325954374602654648375728569563042409950449725313263852680153569067036889691446314415540363604570736238347304348961653899125211516097740155522741851099223516064564967159760925779815019544706 (-881907656029300749/250000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1607797761803444310425416033407694397784021267219185832641231057096285722268787443658730515058515643163923644887615293636507199017713468880382659839455305665495509182677153194508654608130882869950057240403514805291186118203542569338129279410372877 (-175263656066691951/50000000000000000:ℚ) true)))

private theorem p448_cap_checked : ∀ j,ClippedCapPowers.Valid (p448_model.capPower j) (p448_model.caps j) (3:ℚ) := by
  decide +kernel

private def p448_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤151) (j : Fin n) :
    Fin 151 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p448_supportThrough32 : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p448_supportThrough64 : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p448_supportThrough96 : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p448_supportThrough128 : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((p448_model.core.support (p448_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p448_supportThrough151 : ∀ j : Fin 23,((p448_model.core.support (p448_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 23,((p448_model.core.support (p448_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p448_support_checked : ∀ j,((p448_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p448_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p448_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p448_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p448_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p448_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p448_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : p448_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p448_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h151 : j.val<151
  · let offset : Fin 23 := ⟨j.val-128,by omega⟩
    have atIndex : p448_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := p448_supportThrough151 offset
    rwa [atIndex] at valid
  omega

private def p448_packedTree0 : ScopedClippedTree 151 23 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3065376488130675359222703466970724026417227704914933687318249661422601742172593489096780099180159947784805966985689145442643053100408102428461473124274203736022509213579614936121275354446508853711243776328512917594084787186368516742424978650956032 (-882650013689932509/250000000000000000:ℚ) true)

private theorem p448_packedTree0OK : p448_packedTree0.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def p448_packedTree1 : ScopedClippedTree 151 23 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3088811224855031545164893902718673810978964019329061847371542788540688099519105795126602594251034981215237279191714619102985689049335277701201594272070394026341532612369729874220579671138687041760977543383653025847872755249071452804294414221312259 (-177879572286370281/50000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1131165251025672327240617884218489519108120269183788939189615958629967694688098878470435190565139238431788747956517113838912001080645200611615620245135491174036186910708944659992574963915430770361097342441941214823368900325555829548175929658704133 (-27720388484253220119/7812500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1605466874008251041189745027257764397321562279339711222131002492630838919084518055533154684461211884835375377411685551238893525088638323574697963292366015195483148822303238262577057559009248495730114907000669776021109704751817052326969770895081735 (-444344425236123366603/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1329490806143974174935929435922580819805300735302273746921138109297234803765158895284876581750201010098630644219913275228002882953894574589348360971886144947295661533240871866322989145476600844152954075994862910121532665794841785728990323629609225 (-889519055316135600849/250000000000000000000:ℚ) true)))

private theorem p448_packedTree1OK : p448_packedTree1.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p448_packedTree2 : ScopedClippedTree 151 23 :=
  .split 1 false p448_packedTree0 p448_packedTree1

private theorem p448_packedTree2OK : p448_packedTree2.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree0OK,p448_packedTree1OK⟩

private def p448_packedTree3 : ScopedClippedTree 151 23 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2846126339064956926662766188831127599015086206993378401543774424501159307112263569639272001962473069376728754112456970514055437267909211998293878902758096551931200506760450432277070863161394125746507543273606000460434133482077150280634374531449088 (-43706729964666387/12500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2560816535669737216141480391519599281822051552965953830134070559231070910451112312039638575363732587978827803500161775546354132729328820015035544154408411281407749631065384754489208599919655358409541637202431178940369725272361628946706674389745931 (-885596256879627633/250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2074033066889023456771232218722875684461217417655387698727888630593731594361943136242485632393159419602662603535134786212768077469404337610863943651061567411014044291132896675943276750411925363901531888730782674596202159188621467895424356546666625 (-3532024315786675167/1000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1840686631124471301123520757385389945642539898839892426737358773905198105155268091367145300033016764711853623608832977575305902691785381766107398688532380756589218812516985847296103154920944523387054293837856703377849367347449105644848979968393481 (-882583050672420205941/250000000000000000000:ℚ) true))))

private theorem p448_packedTree3OK : p448_packedTree3.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def p448_packedTree4 : ScopedClippedTree 151 23 :=
  .split 2 false p448_packedTree2 p448_packedTree3

private theorem p448_packedTree4OK : p448_packedTree4.check p448_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree2OK,p448_packedTree3OK⟩

private def p448_packedTree5 : ScopedClippedTree 151 23 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2873096451832239835648701778328825385278198959063481948247096547324930524912137935297654659913849267809399324795547371748956532793384696294469517334388618342801096240070452164217287549539791222719276750782088374073125049261148281365088747264016641 (-889315870746683859/250000000000000000:ℚ) true)

private theorem p448_packedTree5OK : p448_packedTree5.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def p448_packedTree6 : ScopedClippedTree 151 23 :=
  .split 1 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2631352094687309236237863437023817333738964648067906185311775571773762231536856652624038242867234831188790757504599006329061206644113509473585676230574222613311841288831225257911681299218412308611242706780250258300674286348473457018619194307022977 (-442847522749693137/125000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2538183627680935130980220829272393823294398856111450076688919498244313647612348606643676112040872209646363743541385578748398510592427298456437314111939116663609012266959063707790878536223195438266656039438281629243143657460342760003254689870491912 (-443472068333972997921/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1082050375810550188391889794672100706701409854681432000716179139334862422254419044158277346749697028931210954653798076111442353884464496529094955937943900937357055890144540449395078024144672009674150397622186982957759843830597518861754528663306506 (-27705563549886929529/7812500000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2075238466779354499160633328529879936534908062041370954737604862465486632796648379889751790397825009049189050923005071857066290488420033872197976943407907391029874491095339559238335694228314662333380129684476987680628007793671468533354058178494724 (-88633282566828628221/25000000000000000000:ℚ) true))

private theorem p448_packedTree6OK : p448_packedTree6.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def p448_packedTree7 : ScopedClippedTree 151 23 :=
  .split 0 false p448_packedTree5 p448_packedTree6

private theorem p448_packedTree7OK : p448_packedTree7.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree5OK,p448_packedTree6OK⟩

private def p448_packedTree8 : ScopedClippedTree 151 23 :=
  .split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2387861811732082095018428514508756844858936897866648760986209160534396358702016824893700277482545259723894490370445755282283834118602812620374499859238419035332721861821940310531653086926697253258533952437997797827332407731117913238977172774715649 (-110772223450857861/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1712467616017007328319632950460523068522645447157641723474042076296182272216225226619150221245062497206666054342518791156468030839857441348858631362172478848008441332582240432360227719048931324074664344894791878239034080418916368082833819575697681 (-886283676043325201253/250000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 958495194001051813847237762992584769893698566287010815625411056990970149844801310610269620393595741963941228894591426842363493201477255993659163614830089200709125341651182331505574407959067342661294966588745880752216406876295702334962364142452996 (-882924967244244181467/250000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1563674416329960606319318000552072276741040658164910307596129933262158531621974484365433648493296329918237251779317285614138228049103939936802408106101338454146504157339344104571570419228818439672702148526422312627223575499425792515424740709368077 (-87922736197365581589/25000000000000000000:ℚ) true))

private theorem p448_packedTree8OK : p448_packedTree8.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def p448_packedTree9 : ScopedClippedTree 151 23 :=
  .split 2 false p448_packedTree7 p448_packedTree8

private theorem p448_packedTree9OK : p448_packedTree9.check p448_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree7OK,p448_packedTree8OK⟩

private def p448_packedTree10 : ScopedClippedTree 151 23 :=
  .split 0 true p448_packedTree4 p448_packedTree9

private theorem p448_packedTree10OK : p448_packedTree10.check p448_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree4OK,p448_packedTree9OK⟩

private def p448_packedTree11 : ScopedClippedTree 151 23 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2982514531401434607250924104673309607043944895830819150925946086824261076430137847992676409872324496864221707119499136917868592697941059922222896777662433222212095348132021231183054306047079661143836642703321642541209424877884637351434886996427008 (-868642415961808719/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2676286854167094584722502670577667833386206413418382728453135325551400942086405875244503180801812610153476534146480748582531912552270364599779469703302245663434625247506360419175032193528545664839036385307720276334672037103805234983883650081329282 (-1766033551718825529/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9833896125863/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2770778010395797477344426181100077012320778944663037611610270451005658493246803976985949316142505429458819933136760022775571903509214773629200378057045927009916964784240078392422583336828533957926232025652616024476930734949362448760052371980570900 (-3528515480296849380219/1000000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1789234200099722992161208465093200767830260053098566882663086741410112460776392413012154937935880917863158143210321539405224194864287973864287586471373602185693978620217887503583714787005864827468714767062453484973338783742047059585541852525744258 (-881891631006294057/250000000000000000:ℚ) true)))

private theorem p448_packedTree11OK : p448_packedTree11.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def p448_packedTree12 : ScopedClippedTree 151 23 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2157853264176745517357972402710650791967926983608183782434871504038031705564203412490323182121897010453558085237900298433529225101831919783821655652229790828410378031662095152819659288013456105844896706333592658571431363145732668493752266419732748 (-442371752771282571/125000000000000000:ℚ) true)

private theorem p448_packedTree12OK : p448_packedTree12.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def p448_packedTree13 : ScopedClippedTree 151 23 :=
  .split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2499273966226815899795911433519860770153774381328799646217720129498054084834009693766504065240196177630507888269841463539040969409207466867579501602469837909438192085566486469866990747046319530490252410721499370360709806404123447782925984114974850 (-441965597790202971/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2445712593309149605976954697341152457445495386090773181696035265242727374495727556867494314672163957887028006602837513324981809697320035169631297477510214173475104627218640830010990788452374304601643047800761207169697858648783046440412772011200642 (-6906851603010202767/1953125000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1796074723359122059165828819999124688370483600423983655809263903852758362404036695496654389618163175817755163473997827966704625900128546877497854264124842058494435529069406884225743579754273164427934252752786218020427386803659692836378386189017218 (-438414253977373813971/125000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1749568630650070420027159882879541715257406306826606559717325954374602654648375728569563042409950449725313263852680153569067036889691446314415540363604570736238347304348961653899125211516097740155522741851099223516064564967159760925779815019544706 (-881907656029300749/250000000000000000:ℚ) true))

private theorem p448_packedTree13OK : p448_packedTree13.check p448_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def p448_packedTree14 : ScopedClippedTree 151 23 :=
  .split 1 false p448_packedTree12 p448_packedTree13

private theorem p448_packedTree14OK : p448_packedTree14.check p448_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree12OK,p448_packedTree13OK⟩

private def p448_packedTree15 : ScopedClippedTree 151 23 :=
  .split 2 false p448_packedTree11 p448_packedTree14

private theorem p448_packedTree15OK : p448_packedTree15.check p448_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree11OK,p448_packedTree14OK⟩

private def p448_packedTree16 : ScopedClippedTree 151 23 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1607797761803444310425416033407694397784021267219185832641231057096285722268787443658730515058515643163923644887615293636507199017713468880382659839455305665495509182677153194508654608130882869950057240403514805291186118203542569338129279410372877 (-175263656066691951/50000000000000000:ℚ) true)

private theorem p448_packedTree16OK : p448_packedTree16.check p448_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def p448_packedTree17 : ScopedClippedTree 151 23 :=
  .split 0 true p448_packedTree15 p448_packedTree16

private theorem p448_packedTree17OK : p448_packedTree17.check p448_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree15OK,p448_packedTree16OK⟩

private def p448_packedTree18 : ScopedClippedTree 151 23 :=
  .split 2 true p448_packedTree10 p448_packedTree17

private theorem p448_packedTree18OK : p448_packedTree18.check p448_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p448_packedTree10OK,p448_packedTree17OK⟩

private theorem p448_tree_checked : p448_tree.check p448_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  rw [show p448_tree=p448_packedTree18 from rfl]
  exact p448_packedTree18OK

private theorem p448_numeric300PositiveNoncyclic3d1To301d100SharedTbfhGrouped4Support16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p448_model.core.parameters p X p448_model.core.orders p448_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p448_model.core.signs i (p448_model.core.orders i 0))
    (bank : p448_tree.BanksSound p448_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).Contains X p448_model.core.orders p448_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p448_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,p448_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p448_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p448_cap_checked,fun j => Fin.elim0 j⟩ ranges p448_tree bank p448_tree_checked

theorem exclude300PositiveNoncyclic3d1To301d100SharedTbfhGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (p448_model.core.parameters.k:ℝ) (p448_model.core.parameters.A:ℝ)
      (p448_model.core.parameters.d:ℝ) (pairOrbitRow P) p448_model.core.orders p448_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).Contains (pairOrbitRow P) p448_model.core.orders p448_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(3:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p448_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p448_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p448_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p448_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p448_model.core.parameters.firstTail:ℝ)+(p448_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (100/201 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(1/2 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p448_model.core.signs i (p448_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p448_numeric300PositiveNoncyclic3d1To301d100SharedTbfhGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
              · exact fun _ j => Fin.elim0 j
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · exact fun _ j => Fin.elim0 j
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · constructor
            · exact fun _ j => Fin.elim0 j
            · constructor
              · exact fun _ j => Fin.elim0 j
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
            · intro region
              simp only [RatioRanges.Contains] at region
              have pair0 (r : Fin 3) : (![(⟨(48846731287/78125000000:ℚ), (9251947802949/10000000000000:ℚ)⟩ : RatInterval),(⟨(2686593123149/10000000000000:ℚ), (833188789269/1250000000000:ℚ)⟩ : RatInterval),(⟨(2137962089501/10000000000000:ℚ), (1156493475369/5000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
                fin_cases r
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
                  have ranges := region 0
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 0).loM=(1/2:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 0).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 0).loS=(0:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 0).hiS=(1/4:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (0 : ℝ) (1/4 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect6 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
                  rw [show e 0=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
                    simpa only [show p448_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 0 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
                  have ranges := region 1
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 1).loM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 1).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 1).loS=(3/4:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 1).hiS=(1:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect7 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
                  rw [show e 1=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
                    simpa only [show p448_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 1 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
                  have ranges := region 2
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 2).loM=(0:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 2).hiM=(1/2:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 2).loS=(1/2:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) 2).hiS=(1:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (1/2 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic3d1To301d100SharedRect8 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
                  rw [show e 1=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
                    simpa only [show p448_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 2 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
              have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 1 0 hα hβ pair0
              have level0 : (⟨(-248312642117/2500000000000:ℚ), (4834465815339/5000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 1) 0) :=
                RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
              have endpoint0 : signedCoordinatePower (1/(p-1)) (4834465815339/5000000000000 : ℝ)≤(9833896125863/10000000000000 : ℝ) := by
                rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(4834465815339/5000000000000 : ℝ))]
                exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(4834465815339/5000000000000 : ℝ)) (by norm_num : (4834465815339/5000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(4834465815339/5000000000000:ℚ)) (y:=(9833896125863/10000000000000:ℚ)) (p:=(100/201:ℚ)) ⟨4834465815339, 2500000000000, -1⟩ ⟨9833896125863, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
              have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 1) 0
                (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9833896125863/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9833896125863/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 1 0-(fun t => (9833896125863/10000000000000:ℚ)*rowForm 1 t)) := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
          · exact fun _ j => Fin.elim0 j
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · constructor
            · constructor
              · exact fun _ j => Fin.elim0 j
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
            · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordered : OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ)
      (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(1950237500000000000000/2200816614276976057291:ℚ), (27331/29662:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(6250/7459:ℚ), (12500/14831:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region :
      (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]] ∨
      (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]] ∨
      ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  rcases region with box0 | box1 | box2
  · exact exclude300PositiveNoncyclic3d1To301d100SharedTbfgjdkGrouped4Support16 P hL hU ordered floor context hα hβ box0
  · exact exclude300PositiveNoncyclic3d1To301d100SharedTbfgjdlGrouped4Support16 P hL hU ordered floor context hα hβ box1
  · exact exclude300PositiveNoncyclic3d1To301d100SharedTbfhGrouped4Support16 P hL hU ordered floor context hα hβ box2

#print axioms solution
