-- Prove2me | solution 1 for nearOriginHighDiscountPackingForcesPositiveLebesgueLocusV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:58:08.10268+00:00
-- url     : https://prove2.me/submissions/fc4cc3d9-431d-495e-b2c2-b02e9517d318

import Mathlib
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (H : ℝ → ℝ≥0∞) (hHm : Measurable H) (hH1 : ∀ x, H x ≤ 1)
    (h00 : 0 < (H 0).toReal) (hAdd : ∀ x y, (H x).toReal * (H y).toReal ≤ (H (x+y)).toReal)
    (ε : ℝ) (hε : 0 < ε)
    (hGap : ∀ x : ℝ, x ≠ 0 → |x| < ε →
      3*((H 0).toReal)^2/8 ≤ (H x).toReal → (H 0).toReal/2 ≤ (H x).toReal)
    (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) (hs1 : ∀ n, |s n| ≤ 6)
    (hh : ∀ n, 3*(H 0).toReal/4 ≤ (H (s n)).toReal)
    (hLower : ∀ r : ℝ, 0 < r → ∀ x : ℝ,
      H x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r)))
    (G : ℕ → ℝ → ℝ≥0∞) (hGm : ∀ n, Measurable (G n)) (hG1 : ∀ n x, G n x ≤ 1)
    (hGl : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (H x)))
    (hUpper : ∀ n, ∀ᵐ x ∂volume, let r := |s n|/6
      M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) :
    0 < volume {x | 0 < H x} := by
  have firstDiscountDropPackingBoundsSmallOriginMassV1
      (M : Measure ℝ) [IsProbabilityMeasure M]
      (h : ℝ → ℝ) (h0 : 0 < h 0) (h01 : h 0 ≤ 1)
      (hAdd : ∀ x y, h x * h y ≤ h (x+y))
      (ε : ℝ) (hε : 0 < ε)
      (hGap : ∀ x : ℝ, x ≠ 0 → |x| < ε → (3*(h 0)^2/8 ≤ h x) → h 0/2 ≤ h x)
      (r : ℝ) (hr : r ≠ 0) (hhr : 3*h 0/4 ≤ h r)
      (hLower : ∀ x, ENNReal.ofReal (h x) * M (Icc (-|r|/3) (|r|/3)) ≤
        M (Icc (x-|r|/3) (x+|r|/3))) :
      M (Icc (-|r|/3) (|r|/3)) ≤ ENNReal.ofReal (2*|r|/(h 0*ε)) := by
    classical
    let m := M (Icc (-|r|/3) (|r|/3))
    let I (i : ℕ) : Set ℝ := Icc ((i:ℝ)*r-|r|/3) ((i:ℝ)*r+|r|/3)
    have hm : m ≠ ⊤ := measure_ne_top _ _
    by_cases hm0 : m = 0
    · rw [show M (Icc (-|r|/3) (|r|/3)) = m from rfl,hm0]
      exact bot_le
    have hrr : 0 < |r| := abs_pos.mpr hr
    have hI : Pairwise (fun i j => Disjoint (I i) (I j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hi hj
      change (i:ℝ)*r-|r|/3 ≤ x ∧ x ≤ (i:ℝ)*r+|r|/3 at hi
      change (j:ℝ)*r-|r|/3 ≤ x ∧ x ≤ (j:ℝ)*r+|r|/3 at hj
      have hh : |((i:ℝ)*r-((j:ℝ)*r))| ≤ 2*|r|/3 := by
        exact abs_le.mpr ⟨by linarith [hj.1,hi.2], by linarith [hi.1,hj.2]⟩
      have hd : 1 ≤ |(i:ℝ)-(j:ℝ)| := by
        rcases lt_or_gt_of_ne hij with hhij|hhji
        · have h1 : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhij
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have h1 : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hhji
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hn : |r| ≤ |((i:ℝ)*r-((j:ℝ)*r))| := by
        rw [← sub_mul,abs_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd hrr.le
      linarith
    let z := ENNReal.ofReal (h 0/2) * m
    have hz : z ≠ 0 := mul_ne_zero ((ENNReal.ofReal_pos.mpr (by positivity)).ne') hm0
    have hzTop : z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm
    have hstep (i : ℕ) (hi : h 0/2 ≤ h ((i:ℝ)*r)) : z ≤ M (I i) := by
      change ENNReal.ofReal (h 0/2) * m ≤ M (I i)
      exact (by gcongr : ENNReal.ofReal (h 0/2) * m ≤ ENNReal.ofReal (h ((i:ℝ)*r)) * m).trans
        (hLower ((i:ℝ)*r))
    have hex : ∃ k : ℕ, h ((k:ℝ)*r) < h 0/2 := by
      by_contra! hn
      have hs : (∑' _ : ℕ, z) ≤ M (⋃ i, I i) := by
        rw [measure_iUnion hI (fun _ => measurableSet_Icc)]
        exact ENNReal.tsum_le_tsum (fun i => hstep i (hn i))
      rw [ENNReal.tsum_const_eq_top_of_ne_zero hz] at hs
      exact measure_ne_top M _ (top_le_iff.mp hs)
    let k := Nat.find hex
    have hk : h ((k:ℝ)*r) < h 0/2 := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro he
      rw [he,Nat.cast_zero,zero_mul] at hk
      linarith
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hBefore (i : ℕ) (hi : i < k) : h 0/2 ≤ h ((i:ℝ)*r) :=
      le_of_not_gt (Nat.find_min hex hi)
    have hkL : 3*(h 0)^2/8 ≤ h ((k:ℝ)*r) := by
      have hJ := hBefore j (by rw [hj]; exact Nat.lt_succ_self _)
      have hprod : (h 0/2)*(3*h 0/4) ≤ h ((j:ℝ)*r)*h r :=
        mul_le_mul hJ hhr (by positivity) (by linarith)
      have hh := hAdd ((j:ℝ)*r) r
      have he : ((j:ℝ)*r)+r = ((k:ℝ)*r) := by rw [hj,Nat.cast_succ,add_mul,one_mul]
      rw [he] at hh
      nlinarith [hprod.trans hh]
    have hkR : ε ≤ |((k:ℝ)*r)| := by
      by_contra! hm'
      exact (not_le_of_gt hk) (hGap _ (mul_ne_zero (by exact_mod_cast hk0) hr) hm' hkL)
    have hsum : ((k:ℕ):ℝ≥0∞) * z ≤ 1 := by
      calc
        _ = ∑ _i ∈ Finset.range k, z := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range k, M (I i) := Finset.sum_le_sum (fun i hi => hstep i (hBefore i (Finset.mem_range.mp hi)))
        _ = M (⋃ i ∈ Finset.range k, I i) := by rw [← measure_biUnion_finset (fun i _ j _ hij => hI hij) (fun _ _ => measurableSet_Icc)]
        _ ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have hsum' : (k:ℝ)*(h 0/2 * m.toReal) ≤ 1 := by
      have hh := ENNReal.toReal_mono (by norm_num) hsum
      simpa [z,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ h 0/2)] using hh
    have hkr' : ε ≤ (k:ℝ)*|r| := by simpa [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] using hkR
    have hle : m.toReal ≤ 2*|r|/(h 0*ε) := by
      apply (le_div_iff₀ (mul_pos h0 hε)).mpr
      have hmul := mul_le_mul_of_nonneg_left hkr' (mul_nonneg (ENNReal.toReal_nonneg (a := m)) h0.le)
      have hmul' := mul_le_mul_of_nonneg_right hsum' hrr.le
      nlinarith [hmul,hmul']
    exact (ENNReal.toReal_le_toReal hm ENNReal.ofReal_ne_top).mp (by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*|r|/(h 0*ε))] using hle)

  have scaledIntervalOccupationLowerBoundsForcePositiveIntegralOfHitLimitV1
      (M : Measure ℝ) [IsFiniteMeasure M]
      (a b : ℝ) (hmass : 0 < M (Icc a b))
      (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1)
      (B : ℝ≥0∞) (hB : B ≠ ⊤)
      (H : ℕ → ℝ → ℝ≥0∞) (hHm : ∀ n, Measurable (H n))
      (hH1 : ∀ n x, H n x ≤ 1) (L : ℝ → ℝ≥0∞) (hLm : Measurable L)
      (hLim : ∀ x, Tendsto (fun n => H n x) atTop (𝓝 (L x)))
      (hbound : ∀ n, ∀ᵐ x ∂volume, ENNReal.ofReal ((r n)⁻¹) *
        M (Icc (x-r n) (x+r n)) ≤ B * H n x) :
      0 < ∫⁻ x, L x ∂volume := by
    classical
    let I := Icc (a-1) (b+1)
    let V := volume.restrict I
    have hI : MeasurableSet I := measurableSet_Icc
    letI : IsFiniteMeasure V := ⟨by simp [V,I,Measure.restrict_apply_univ,Real.volume_Icc]⟩
    have hAvg (n : ℕ) : (2:ℝ≥0∞) * M (Icc a b) ≤ B * ∫⁻ x, H n x ∂V := by
      let c := ENNReal.ofReal ((r n)⁻¹)
      let g (x y : ℝ) : ℝ≥0∞ := if y ∈ Icc (x-r n) (x+r n) then c else 0
      have hg : Measurable (Function.uncurry g) := by
        apply Measurable.ite
        · exact (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
        · exact measurable_const
        · exact measurable_const
      have hleft (x : ℝ) : (∫⁻ y, g x y ∂M) = c * M (Icc (x-r n) (x+r n)) := by
        have h : (fun y => g x y) = (Icc (x-r n) (x+r n)).indicator (fun _ => c) := by
          funext y
          by_cases hy : y ∈ Icc (x-r n) (x+r n)
          · rw [indicator_of_mem hy]; exact if_pos hy
          · rw [indicator_of_notMem hy]; exact if_neg hy
        rw [h]
        rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
      have hswap (x y : ℝ) : y ∈ Icc (x-r n) (x+r n) ↔ x ∈ Icc (y-r n) (y+r n) := by
        constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
      have hright (y : ℝ) (hy : y ∈ Icc a b) : (∫⁻ x, g x y ∂V) = 2 := by
        have hS : Icc (y-r n) (y+r n) ⊆ I := by
          rintro x ⟨hx₁,hx₂⟩
          exact ⟨by linarith [hy.1,hr1 n],by linarith [hy.2,hr1 n]⟩
        have h : (fun x => g x y) = (Icc (y-r n) (y+r n)).indicator (fun _ => c) := by
          funext x
          by_cases hx : x ∈ Icc (y-r n) (y+r n)
          · rw [indicator_of_mem hx]; exact if_pos ((hswap x y).mpr hx)
          · rw [indicator_of_notMem hx]; exact if_neg (fun hp => hx ((hswap x y).mp hp))
        rw [h]
        rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        rw [show V = volume.restrict I from rfl,Measure.restrict_apply measurableSet_Icc,
          inter_eq_left.mpr hS,Real.volume_Icc]
        have he : y+r n-(y-r n)=2*r n := by ring
        rw [he,show c = ENNReal.ofReal ((r n)⁻¹) from rfl,← ENNReal.ofReal_mul (inv_nonneg.mpr (hr n).le)]
        rw [show (r n)⁻¹*(2*r n) = 2 from by field_simp [(hr n).ne'] <;> ring]
        norm_num
      calc
        _ = ∫⁻ y, (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ∂M := by
          rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        _ ≤ ∫⁻ y, ∫⁻ x, g x y ∂V ∂M := by
          apply lintegral_mono
          intro y
          change (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ≤ ∫⁻ x, g x y ∂V
          by_cases hy : y ∈ Icc a b
          · rw [indicator_of_mem hy,hright y hy]
          · rw [indicator_of_notMem hy]
            exact bot_le
        _ = ∫⁻ x, ∫⁻ y, g x y ∂M ∂V := (lintegral_lintegral_swap hg.aemeasurable).symm
        _ ≤ ∫⁻ x, B * H n x ∂V := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (hbound n)] with x hx
          change (∫⁻ y, g x y ∂M) ≤ B * H n x
          rw [hleft x]
          exact hx
        _ = _ := lintegral_const_mul' B (H n) hB
    by_contra! hh
    have hzero : (∫⁻ x, L x ∂volume) = 0 := nonpos_iff_eq_zero.mp hh
    have hae := (lintegral_eq_zero_iff hLm).mp hzero
    have hl : Tendsto (fun n => ∫⁻ x, H n x ∂V) atTop (𝓝 (0:ℝ≥0∞)) := by
      rw [← lintegral_zero]
      apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
      · exact Eventually.of_forall hHm
      · exact Eventually.of_forall (fun n => Eventually.of_forall (hH1 n))
      · rw [lintegral_one]
        exact measure_ne_top _ _
      · filter_upwards [ae_restrict_of_ae hae] with x hx
        have he : L x = 0 := hx
        simpa only [he] using hLim x
    have ht : Tendsto (fun n => B * (∫⁻ x, H n x ∂V)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (Or.inr hB)
    have he : (2:ℝ≥0∞) * M (Icc a b) ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall hAvg)
    exact not_lt_of_ge he (ENNReal.mul_pos (by norm_num) hmass.ne')
  let r (n : ℕ) := |s n|/6
  let c := (H 0).toReal
  let B := ENNReal.ofReal (12 / (c*ε))
  have hc : 0 < c := h00
  have hc1 : c ≤ 1 := by
    simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) (hH1 0)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; exact div_pos (abs_pos.mpr (hs n)) (by norm_num)
  have hr1 (n : ℕ) : r n ≤ 1 := by dsimp [r]; linarith [hs1 n]
  have hbound (n : ℕ) : ENNReal.ofReal (r n)⁻¹ * M (Icc (-(2*r n)) (2*r n)) ≤ B := by
    have ht := firstDiscountDropPackingBoundsSmallOriginMassV1 M (fun x => (H x).toReal) hc hc1
      hAdd ε hε hGap (s n) (hs n) (hh n)
    have ht' : ∀ x : ℝ, ENNReal.ofReal (H x).toReal * M (Icc (-|s n|/3) (|s n|/3)) ≤
        M (Icc (x-|s n|/3) (x+|s n|/3)) := by
      intro x
      rw [ENNReal.ofReal_toReal ((hH1 x).trans_lt ENNReal.one_lt_top).ne]
      have h := hLower (|s n|/3) (by exact div_pos (abs_pos.mpr (hs n)) (by norm_num)) x
      simpa only [neg_div] using h
    have he : 2*r n = |s n|/3 := by dsimp [r]; ring
    have hp : 0 < |s n| := abs_pos.mpr (hs n)
    rw [he,show -( |s n|/3)= -|s n|/3 by ring]
    have hmul : ENNReal.ofReal (r n)⁻¹ * M (Icc (-|s n|/3) (|s n|/3)) ≤
        ENNReal.ofReal (r n)⁻¹ * ENNReal.ofReal (2 * |s n| / ((H 0).toReal * ε)) := by
      gcongr
      exact ht ht'
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hr n).le)]
    congr 1
    dsimp [r,B]
    field_simp [hp.ne',hc.ne',hε.ne'] <;> ring
  have hg (n : ℕ) : ∀ᵐ x ∂volume,
      ENNReal.ofReal ((r n)⁻¹) * M (Icc (x-r n) (x+r n)) ≤ B * G n x := by
    filter_upwards [hUpper n] with x hx
    change M (Icc (x-r n) (x+r n)) ≤ G n x * M (Icc (-(2*r n)) (2*r n)) at hx
    calc
      _ ≤ ENNReal.ofReal ((r n)⁻¹) * (G n x * M (Icc (-(2*r n)) (2*r n))) := by gcongr
      _ = (ENNReal.ofReal ((r n)⁻¹) * M (Icc (-(2*r n)) (2*r n))) * G n x := by ac_rfl
      _ ≤ _ := by gcongr; exact hbound n
  have hM : M ≠ 0 := by intro hz; have hu : M univ = 1 := measure_univ; simp [hz] at hu
  obtain ⟨N,hN⟩ := exists_pos_ball (μ := M) (0:ℝ) hM
  have hmass : 0 < M (Icc (-(N:ℝ)) N) :=
    hN.trans_le (measure_mono (fun x hx => by
      change dist x 0 < (N:ℝ) at hx
      rw [Real.dist_eq,sub_zero] at hx
      exact abs_le.mp hx.le))
  have hInt := scaledIntervalOccupationLowerBoundsForcePositiveIntegralOfHitLimitV1
    M (-(N:ℝ)) N hmass r hr hr1 B ENNReal.ofReal_ne_top G hGm hG1 H hHm hGl hg
  rw [lintegral_pos_iff_support hHm] at hInt
  change 0 < volume {x | H x ≠ 0} at hInt
  simpa only [pos_iff_ne_zero] using hInt
