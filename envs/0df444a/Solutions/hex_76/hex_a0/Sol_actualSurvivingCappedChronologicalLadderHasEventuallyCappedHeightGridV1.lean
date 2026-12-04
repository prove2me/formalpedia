-- Prove2me | solution 1 for actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:09:01.60748+00:00
-- url     : https://prove2.me/submissions/ce6a1b35-86c5-40ee-a40b-d47655a97e4a

import Theorems.hex_33.hex_ba.Thm_survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
private theorem monotoneCadlagAtMostKJumpControlsEventuallyAllVanishingIntervalsV1
    (f : NNReal → ℝ) (hm : Monotone f)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → ∃ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z))
    (K C : ℝ) (hK : 0 ≤ K) (hKC : K < C)
    (hJump : ∀ t, 0 < t → ∀ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z) → f t ≤ z+K)
    (T : NNReal) (a b : ℕ → NNReal) (hab : ∀ n, a n ≤ b n) (hb : ∀ n, b n ≤ T)
    (hδ : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, f (b n) - f (a n) ≤ C := by
  by_contra! hBad
  have hBad' : ∃ᶠ n in atTop, C < f (b n) - f (a n) := hBad
  choose j hj1 hj2 using frequently_atTop.mp hBad'
  have hj : Tendsto j atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun m hm => hm.trans (hj1 m)⟩
  have hMem (n : ℕ) : a (j n) ∈ Icc (0:NNReal) T := ⟨zero_le,(hab _).trans (hb _)⟩
  obtain ⟨p,hp,φ,hφ,hpLim⟩ := isCompact_Icc.tendsto_subseq hMem
  have hJP : Tendsto (fun n => j (φ n)) atTop atTop := hj.comp hφ.tendsto_atTop
  have hpA : Tendsto (fun n => a (j (φ n))) atTop (𝓝 p) := hpLim
  have hpB : Tendsto (fun n => b (j (φ n))) atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    have ha := Metric.tendsto_nhds.mp hpA (eps/2) (by positivity)
    have hd := Metric.tendsto_nhds.mp (hδ.comp hJP) (eps/2) (by positivity)
    filter_upwards [ha,hd] with n hn hd'
    have hd'' : dist (a (j (φ n))) (b (j (φ n))) < eps/2 := by
      simpa only [Function.comp_def,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hd'
    have ht := dist_triangle (b (j (φ n))) (a (j (φ n))) p
    rw [dist_comm (b (j (φ n))) (a (j (φ n)))] at ht
    linarith
  let eps : ℝ := (C-K)/3
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hUp : ∀ᶠ x in 𝓝 p, f x ≤ f p+eps := by
    have hWithin : ∀ᶠ x in nhdsWithin p (Ici p), f x < f p+eps :=
      (hRC p).tendsto.eventually (eventually_lt_nhds (lt_add_of_pos_right _ heps))
    obtain ⟨η,hη,hW⟩ := Metric.mem_nhdsWithin_iff.mp hWithin
    apply Metric.mem_nhds_iff.mpr
    refine ⟨η,hη,?_⟩
    intro x hx
    by_cases h : p ≤ x
    · exact (show f x < f p+eps from hW ⟨hx,h⟩).le
    · exact (hm (le_of_not_ge h)).trans (le_add_of_nonneg_right heps.le)
  have hPair : ∃ z : ℝ, f p ≤ z+K ∧ ∀ᶠ x in 𝓝 p, z-eps ≤ f x := by
    rcases eq_or_lt_of_le (zero_le : (0:NNReal) ≤ p) with h|h
    · refine ⟨f p,le_add_of_nonneg_right hK,Eventually.of_forall fun x => ?_⟩
      rw [← h]
      exact (sub_le_self _ heps.le).trans (hm zero_le)
    · obtain ⟨z,hz⟩ := hLeft p h
      refine ⟨z,hJump p h z hz,?_⟩
      have hzle : z ≤ f p := by
        haveI : (nhdsWithin p (Iio p)).NeBot :=
          nhdsWithin_Iio_neBot' (b := p) (c := p) ⟨(0:NNReal),h⟩ le_rfl
        exact le_of_tendsto hz (eventually_mem_nhdsWithin.mono (fun x hx => hm hx.le))
      have hWithin : ∀ᶠ x in nhdsWithin p (Iio p), z-eps < f x :=
        hz.eventually (eventually_gt_nhds (sub_lt_self _ heps))
      obtain ⟨η,hη,hW⟩ := Metric.mem_nhdsWithin_iff.mp hWithin
      apply Metric.mem_nhds_iff.mpr
      refine ⟨η,hη,?_⟩
      intro x hx
      by_cases hl : x < p
      · exact (show z-eps < f x from hW ⟨hx,hl⟩).le
      · exact (sub_le_self _ heps.le).trans (hzle.trans (hm (le_of_not_gt hl)))
  obtain ⟨z,hpz,hLo⟩ := hPair
  obtain ⟨n,hn1,hn2⟩ := ((hpA.eventually hLo).and (hpB.eventually hUp)).exists
  change z-eps ≤ f (a (j (φ n))) at hn1
  change f (b (j (φ n))) ≤ f p+eps at hn2
  have hh := hj2 (φ n)
  dsimp [eps] at hn1 hn2
  linarith
private theorem boundedJumpCadlagMonotonePathEventuallyCapsEqualMeshV1
    (f : NNReal → ℝ) (hm : Monotone f)
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → ∃ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z))
    (K C : ℝ) (hK : 0 ≤ K) (hKC : K < C)
    (hJump : ∀ t, 0 < t → ∀ z : ℝ, Tendsto f (nhdsWithin t (Iio t)) (𝓝 z) → f t ≤ z+K)
    (T : NNReal) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n+1,
      f (((i+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) -
        f ((i:NNReal)*(T/((n+1:ℕ):NNReal))) ≤ C := by
  let h (n : ℕ) := T/((n+1:ℕ):NNReal)
  let g (n i : ℕ) := (i:NNReal)*h n
  have hEnd (n : ℕ) : g n (n+1) = T := by
    dsimp [g,h]
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have hInc (n : ℕ) : Monotone (g n) := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hDist (n i : ℕ) : dist (g n i) (g n (i+1)) = (h n:ℝ) := by
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hInc n (Nat.le_succ i)))]
    unfold g
    push_cast
    ring
  have hZero : Tendsto (fun n => (h n:ℝ)) atTop (𝓝 0) := by
    dsimp only [h]
    push_cast
    have ht : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using ht.const_mul (T:ℝ)
  change ∀ᶠ n in atTop, ∀ i < n+1, f (g n (i+1)) - f (g n i) ≤ C
  by_contra! hBad
  choose j hj1 hj2 using frequently_atTop.mp hBad
  choose i hi1 hi2 using hj2
  let a (n : ℕ) := g (j n) (i n)
  let b (n : ℕ) := g (j n) (i n+1)
  have hjt : Tendsto j atTop atTop := tendsto_atTop.mpr fun r =>
    eventually_atTop.mpr ⟨r,fun n hn => hn.trans (hj1 n)⟩
  have hδ : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
    simpa only [a,b,hDist,Function.comp_def] using hZero.comp hjt
  have hGood := monotoneCadlagAtMostKJumpControlsEventuallyAllVanishingIntervalsV1
    f hm hRC hLeft K C hK hKC hJump T a b
    (fun n => hInc _ (Nat.le_succ _))
    (fun n => (hInc _ (Nat.succ_le_of_lt (hi1 n))).trans (hEnd _).le) hδ
  obtain ⟨n,hn⟩ := hGood.exists
  exact (hi2 n).not_ge hn
theorem solution
    {Omega : Type} (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal) (w : Omega)
    (hX0 : X 0 w = 0)
    (hPath : ∀ t : NNReal, ContinuousWithinAt (fun r => X r w) (Ici t) t ∧
      (t = 0 ∨ ∃ z : ℝ, Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z)))
    (hL : HasLocalTimeSupportAtMaximum X L w) (hLm : Monotone (fun t => L t w))
    (K : ℝ) (hK : 0 ≤ K)
    (hJump : ∀ t, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+K)
    (T : NNReal) (hFin : inverseLocalTime L T w ≠ ⊤) :
    let Y (t : NNReal) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
    Monotone (fun t => Y (min t T)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ i < n+1,
      Y (((i+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) -
        Y ((i:NNReal)*(T/((n+1:ℕ):NNReal))) ≤ 2*K+1) := by
  let Y (t : NNReal) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let U (t : NNReal) := Y (min t T)
  have hB (t : NNReal) : BddAbove ((fun r => X r w) '' Icc (0:NNReal) t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun r => X r w)
      (fun r => (hPath r).1) (fun r => by
        rcases (hPath r).2 with h|h
        · subst r; exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,by rintro _ ⟨r,hr,rfl⟩; exact hb ⟨⟨r,hr⟩,rfl⟩⟩
  have hNonneg (t : NNReal) : 0 ≤ runningMaximum X t w := by
    rw [← hX0]
    exact le_csSup (hB t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  let B (t : NNReal) : NNReal × NNReal := let s := (inverseLocalTime L (min t T) w).untopD 0
    (s,(runningMaximum X s w).toNNReal)
  obtain ⟨_,hm,hc⟩ := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w T hFin hPath
  have hBRep (t : NNReal) : ((B t).2:ℝ) = U t :=
    Real.coe_toNNReal _ (hNonneg ((inverseLocalTime L (min t T) w).untopD 0))
  have hUm : Monotone U := by
    intro a b hab
    rw [← hBRep a,← hBRep b]
    exact_mod_cast hm hab
  have hUR (t : NNReal) : ContinuousWithinAt U (Ici t) t := by
    have he : U = fun r => ((B r).2:ℝ) := funext fun r => (hBRep r).symm
    rw [he]
    exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hc t).1.snd
  have hUL (t : NNReal) (ht : 0 < t) : ∃ c : ℝ, Tendsto U (nhdsWithin t (Iio t)) (𝓝 c) := by
    obtain ⟨z,hz⟩ := (hc t).2.resolve_left (ne_of_gt ht)
    refine ⟨(z.2:ℝ),?_⟩
    have hh := (NNReal.continuous_coe.comp continuous_snd).continuousAt.tendsto.comp hz
    exact hh.congr' (Eventually.of_forall fun r => hBRep r)
  have hUJ (t : NNReal) (ht : 0 < t) (c : ℝ)
      (hT : Tendsto U (nhdsWithin t (Iio t)) (𝓝 c)) : U t ≤ c+2*K := by
    by_cases htt : t ≤ T
    · have hh : Tendsto Y (nhdsWithin t (Iio t)) (𝓝 c) := by
        apply hT.congr'
        filter_upwards [eventually_mem_nhdsWithin] with r hr
        change r < t at hr
        simp [U,min_eq_left (hr.le.trans htt)]
      have hfin : inverseLocalTime L t w ≠ ⊤ :=
        ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 t).mp
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr htt)
            (((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 T).mpr hFin))
      change Y (min t T) ≤ _
      rw [min_eq_left htt]
      exact survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1 X L w
        (fun t => (hPath t).1) hB hL hLm K hK
        (fun t ht => (hPath t).2.resolve_left (ne_of_gt ht)) hJump t ht hfin c hh
    · have hh : T < t := lt_of_not_ge htt
      have hCst : U =ᶠ[nhdsWithin t (Iio t)] (fun _ => Y T) := by
        have hR : Ioi T ∈ nhdsWithin t (Iio t) := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hh)
        filter_upwards [hR] with r hr
        have hlt : T < r := hr
        show U r = Y T
        simp [U,min_eq_right hlt.le]
      haveI : (nhdsWithin t (Iio t)).NeBot :=
        nhdsWithin_Iio_neBot' (b := t) (c := t) ⟨(0:NNReal),ht⟩ le_rfl
      have he : c = Y T := tendsto_nhds_unique hT (tendsto_const_nhds.congr' hCst.symm)
      change Y (min t T) ≤ _
      rw [min_eq_right hh.le,← he]
      linarith
  have hMesh := boundedJumpCadlagMonotonePathEventuallyCapsEqualMeshV1
    U hUm hUR hUL (2*K) (2*K+1) (by positivity) (by linarith) hUJ T
  refine ⟨hUm,?_⟩
  filter_upwards [hMesh] with n hn
  intro i hi
  have hEnd : (((n+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) = T := by
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have hle (j : ℕ) (hj : j ≤ n+1) : (j:NNReal)*(T/((n+1:ℕ):NNReal)) ≤ T := by
    calc
      _ ≤ (((n+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) zero_le
      _ = T := hEnd
  have hh := hn i hi
  simpa only [U,min_eq_left (hle i hi.le),min_eq_left (hle (i+1) (Nat.succ_le_of_lt hi))] using hh
