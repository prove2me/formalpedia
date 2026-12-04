-- Prove2me | solution 1 for nonlatticeLevyTripletPrecludesLatticeSupremumTailPotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:01:10.713623+00:00
-- url     : https://prove2.me/submissions/8e678d8d-66ef-4363-9c66-c9fb466be7cc

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Theorems.hex_18.hex_db.Thm_runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
import Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hNL : Pi univ < ⊤ → ∀ d : ℝ, 0 < d → 0 < Pi {x | ∀ k : ℤ, x ≠ d*(k : ℝ)})
    (hNotMon : (¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => X t w)) ∧ (¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w)))
    (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (ν : ℝ) (hν : 0 < ν) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1)
    (U : Measure ℝ) [IsFiniteMeasure U] (q : ℝ) (hq : 0 < q)
    (hTail : ∀ x : ℝ, 0 ≤ x → P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
      ENNReal.ofReal q * U (Ioi x)) : Kyprianou.Ch05.NonLatticeMeasure U := by
  have measurableRawPathSupremumFunctionalV1 :
      ∃ M : (NNReal → ℝ) → ℝ, Measurable M ∧ (∀ f, 0 ≤ M f) ∧
        (∀ f c, 0 ≤ c → (∀ t, f t ≤ c) → M f ≤ c) ∧
        ∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) →
          (∃ c, 0 ≤ c ∧ ∀ t, f t ≤ c) → ∀ t, f t ≤ M f := by
    let r (f : NNReal → ℝ) : ENNReal := ⨆ q : ℚ, ENNReal.ofReal (f (Real.toNNReal (q:ℝ)))
    let M (f : NNReal → ℝ) := (r f).toReal
    have hm : Measurable M := ENNReal.measurable_toReal.comp
      (Measurable.iSup fun q : ℚ => (measurable_pi_apply (Real.toNNReal (q:ℝ))).ennreal_ofReal)
    have hr (f : NNReal → ℝ) (c : ℝ) (hc : ∀ t, f t ≤ c) :
        r f ≤ ENNReal.ofReal c := iSup_le fun q => ENNReal.ofReal_le_ofReal (hc _)
    refine ⟨M,hm,fun _ => ENNReal.toReal_nonneg,?_,?_⟩
    · intro f c hc hf
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hr f c hf)
      simpa only [M,ENNReal.toReal_ofReal hc] using he
    · intro f hf hb t
      obtain ⟨b,hb,hB⟩ := hb
      have hRfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr f b hB)
      by_contra! ht
      have he : ∀ᶠ u in nhdsWithin t (Ici t), M f < f u := (hf t).tendsto (eventually_gt_nhds ht)
      obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp he
      obtain ⟨q,hqt,hqe⟩ := exists_rat_btwn (show (t:ℝ) < (t:ℝ)+ε by linarith)
      have hq0 : 0 ≤ (q:ℝ) := (NNReal.coe_nonneg t).trans hqt.le
      let u := Real.toNNReal (q:ℝ)
      have hu : (u:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq0
      have hut : t ≤ u := by exact_mod_cast (show (t:ℝ) ≤ (u:ℝ) by rw [hu]; exact hqt.le)
      have hd : u ∈ Metric.ball t ε := by
        change dist u t < ε
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith
      have hfu : M f < f u := hδ ⟨hd,hut⟩
      have hfu0 : 0 ≤ f u := ENNReal.toReal_nonneg.trans hfu.le
      have hh : ENNReal.ofReal (f u) ≤ r f :=
        le_iSup (fun q : ℚ => ENNReal.ofReal (f (Real.toNNReal (q:ℝ)))) q
      exact hfu.not_ge (by simpa only [M,ENNReal.toReal_ofReal hfu0] using ENNReal.toReal_mono hRfin hh)

  have levyDownwardPathsAreBoundedAboveAllTimesV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot) :
      ∀ᵐ w ∂P, ∃ c : ℝ, 0 ≤ c ∧ ∀ t : NNReal, X t w ≤ c := by
    filter_upwards [hDown,hX.2.2.2.2] with w hw hp
    obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp
      (hw.eventually (Filter.eventually_atBot.2 ⟨(0:ℝ),fun _ h => h⟩))
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => X s w)
      (fun u => (hp u).1) (fun u => by
        rcases (hp u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) a
    refine ⟨max b 0,le_max_right _ _,?_⟩
    intro t
    by_cases ht : t ≤ a
    · exact (hb ⟨⟨t,⟨zero_le,ht⟩⟩,rfl⟩).trans (le_max_left _ _)
    · exact (ha t (le_of_not_ge ht)).trans (le_max_right _ _)
  have positivePartUltimateMaximumLawFromPassageTailV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (M : Ω → ℝ) (hM : Measurable M)
      (hPass : ∀ x : ℝ, 0 ≤ x → ∀ᵐ w ∂P,
        (Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w ↔ x < M w))
      (U : Measure ℝ) [IsFiniteMeasure U] (q : ℝ) :
      (P.map M).restrict (Ioi 0) = (ENNReal.ofReal q • U).restrict (Ioi 0)
      ∨ ¬ (∀ x : ℝ, 0 ≤ x →
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
          ENNReal.ofReal q * U (Ioi x)) := by
    classical
    by_cases hTail : ∀ x : ℝ, 0 ≤ x →
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
          ENNReal.ofReal q * U (Ioi x)
    · left
      let V := (P.map M).restrict (Ioi (0:ℝ))
      let W := (ENNReal.ofReal q • U).restrict (Ioi (0:ℝ))
      have hMtail (x : ℝ) (hx : 0 ≤ x) : P.map M (Ioi x) = (ENNReal.ofReal q • U) (Ioi x) := by
        rw [Measure.map_apply hM measurableSet_Ioi,Measure.smul_apply,smul_eq_mul,← hTail x hx]
        apply measure_congr
        filter_upwards [hPass x hx] with w hw
        exact propext hw.symm
      have hTailR (x : ℝ) : V (Ioi x) = W (Ioi x) := by
        rw [show V = _ from rfl,show W = _ from rfl,
          Measure.restrict_apply measurableSet_Ioi,Measure.restrict_apply measurableSet_Ioi]
        by_cases hx : 0 ≤ x
        · rw [inter_eq_left.mpr (Ioi_subset_Ioi hx)]
          exact hMtail x hx
        · rw [inter_eq_right.mpr (Ioi_subset_Ioi (le_of_not_ge hx))]
          exact hMtail 0 le_rfl
      have hUniv : V univ = W univ := by
        have h₀ := hTailR 0
        simpa only [V,W,Measure.restrict_apply measurableSet_Ioi,
          Measure.restrict_apply MeasurableSet.univ,inter_self,univ_inter] using h₀
      have hVfinite : V univ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top (P.map M) univ)
        (Measure.restrict_le_self _)
      have hWfinite : W univ ≠ ⊤ := by rwa [← hUniv]
      letI : IsFiniteMeasure V := ⟨lt_top_iff_ne_top.mpr hVfinite⟩
      letI : IsFiniteMeasure W := ⟨lt_top_iff_ne_top.mpr hWfinite⟩
      apply Measure.ext_of_Iic V W
      intro x
      rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top V _),
        measure_compl measurableSet_Ioi (measure_ne_top W _),hUniv,hTailR]
    · exact Or.inr hTail
  have cramerUnitMeanAndDownwardDriftForceUnboundedUpperSupportV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
      (ν : ℝ) (hν : 0 < ν) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1) :
      ∀ R : ℝ, ∃ n : ℕ, 0 < P {w | R < X (n:NNReal) w} := by
    classical
    obtain ⟨hM,h0,hStation,hInd,hPath⟩ := hX
    let g (w : Ω) := Real.exp (ν*X 1 w)
    have hig : Integrable g P := by
      by_contra hh
      have hOne' : (∫ w,g w ∂P) = 1 := hOne
      rw [integral_undef hh] at hOne'
      exact zero_ne_one hOne'
    have hPos : 0 < P {w | 0 < X 1 w} := by
      by_contra! hn
      have hNeg : ∀ᵐ w ∂P, X 1 w ≤ 0 := by
        rw [ae_iff]
        simpa only [not_le] using le_antisymm hn bot_le
      have hgn : ∀ᵐ w ∂P, 0 ≤ 1 - g w := hNeg.mono fun w hw =>
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le hw))
      have hs : Integrable (fun w => 1-g w) P := (integrable_const (1:ℝ)).sub hig
      have hx : (∫ w, 1-g w ∂P) = 0 := by
        rw [integral_sub (integrable_const (1:ℝ)) hig]
        simp [show (∫ w,g w ∂P) = 1 from hOne]
      have hz : ∀ᵐ w ∂P, 1-g w = 0 := (integral_eq_zero_iff_of_nonneg_ae hgn hs).mp hx
      have hx0 : ∀ᵐ w ∂P, X 1 w = 0 := by
        filter_upwards [hz] with w hw
        have he : Real.exp (ν * X 1 w) = Real.exp 0 := by
          rw [Real.exp_zero]
          change 1 - Real.exp (ν*X 1 w) = 0 at hw
          linarith
        exact (mul_eq_zero.mp (Real.exp_injective he)).resolve_left hν.ne'
      have hAll : ∀ n : ℕ, ∀ᵐ w ∂P, X (n:NNReal) w = 0 := by
        intro n
        induction n with
        | zero => simpa using h0
        | succ n ih =>
          have hDiff : ∀ᵐ w ∂P, X ((n:NNReal)+1) w - X (n:NNReal) w = 0 := by
            rw [ae_iff]
            let N := ({0} : Set ℝ)ᶜ
            have hN : MeasurableSet N := (measurableSet_singleton _).compl
            have hE := congrArg (fun m : Measure ℝ => m N) (hStation (n:NNReal) 1)
            change (Measure.map (fun w => X ((n:NNReal)+1) w-X (n:NNReal) w) P) N = (Measure.map (X 1) P) N at hE
            rw [Measure.map_apply (show Measurable (fun w => X ((n:NNReal)+1) w-X (n:NNReal) w) from (hM _).sub (hM _)) hN,
                Measure.map_apply (hM _) hN] at hE
            exact hE.trans (ae_iff.mp hx0)
          filter_upwards [hDiff,ih] with w hw hi
          rw [Nat.cast_succ]
          linarith
      obtain ⟨w,hw,hw'⟩ := (hDown.and (ae_all_iff.mpr hAll)).exists
      have hNear : ∀ᶠ n : ℕ in atTop, X (n:NNReal) w ≤ -1 :=
        (hw.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_atBot.2 ⟨-1,fun _ h => h⟩)
      obtain ⟨n,hn⟩ := hNear.exists
      rw [hw' n] at hn
      linarith
    have hUnion : {w | 0 < X 1 w} = ⋃ n : ℕ, {w | 1/((n:ℝ)+1) < X 1 w} := by
      ext w
      simp only [mem_setOf_eq,mem_iUnion]
      constructor
      · intro hw
        obtain ⟨n,hn⟩ := exists_nat_gt (1/(X 1 w))
        have hn' : 1/(X 1 w) < (n:ℝ)+1 := by linarith
        refine ⟨n,(div_lt_iff₀ (by positivity)).mpr ?_⟩
        have hh := (div_lt_iff₀ hw).mp hn'
        simpa [mul_comm] using hh
      · rintro ⟨n,hn⟩
        exact (show (0:ℝ) < 1/((n:ℝ)+1) by positivity).trans hn
    obtain ⟨k,hk⟩ : ∃ k : ℕ, 0 < P {w | 1/((k:ℝ)+1) < X 1 w} := by
      by_contra! hh
      rw [hUnion] at hPos
      have hz : P (⋃ n : ℕ, {w | 1/((n:ℝ)+1) < X 1 w}) = 0 :=
        measure_iUnion_null (fun n => le_antisymm (hh n) bot_le)
      exact hPos.ne' hz
    let a := 1/((k:ℝ)+1)
    have ha : 0 < a := by positivity
    intro R
    obtain ⟨n,hn⟩ := exists_nat_gt (R/a)
    have hn' : R < (n:ℝ)*a := (div_lt_iff₀ ha).mp hn
    let t (i : Fin (n+1)) : NNReal := i.val
    let D (i : Fin n) (w : Ω) := X (t i.succ) w - X (t i.castSucc) w
    have ht : StrictMono t := by
      intro i j hij
      change ((i.val : ℕ):NNReal) < ((j.val : ℕ):NNReal)
      exact_mod_cast hij
    let E : Set Ω := {w | ∀ i : Fin n, a < D i w}
    have he : P E = ∏ i : Fin n, P {w | a < D i w} := by
      exact hInd n t ht (fun _ => Ioi a) (fun _ => measurableSet_Ioi)
    have hEvery (i : Fin n) : P {w | a < D i w} = P {w | a < X 1 w} := by
      have hh := hStation (t i.castSucc) 1
      have hi : t i.castSucc+1 = t i.succ := by simp [t,Nat.cast_succ]
      rw [hi] at hh
      have h := congrArg (fun m : Measure ℝ => m (Ioi a)) hh
      change (Measure.map (D i) P) (Ioi a) = (Measure.map (X 1) P) (Ioi a) at h
      rw [Measure.map_apply (show Measurable (D i) from (hM _).sub (hM _)) measurableSet_Ioi,
        Measure.map_apply (hM _) measurableSet_Ioi] at h
      exact h
    have hePos : 0 < P E := by
      rw [he]
      apply pos_iff_ne_zero.mpr
      exact Finset.prod_ne_zero_iff.mpr fun i _ => ((hEvery i).symm ▸ hk).ne' 
    have hInit : ∀ᵐ w ∂P, w ∈ E → R < X (n:NNReal) w := by
      filter_upwards [h0] with w hw hE
      have aux (m : ℕ) (hm : m ≤ n) : (m:ℝ)*a ≤ X (m:NNReal) w := by
        induction m with
        | zero => simpa [hw]
        | succ m ih =>
          have hh := hE ⟨m,hm⟩
          change a < X ((m+1:ℕ):NNReal) w - X (m:NNReal) w at hh
          simp only [Nat.cast_succ] at hh ⊢
          nlinarith [ih (Nat.le_of_succ_le hm)]
      exact hn'.trans_le (aux n le_rfl)
    exact ⟨n,hePos.trans_le (measure_mono_ae hInit)⟩
  have latticeAtUnitTimeForcesFiniteLevyMeasureOnLatticeV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
      (hT : IsLevyKhintchineTriplet P X b σ Pi)
      (d : ℝ) (hd : 0 < d) (hLat : ∀ᵐ w ∂P, ∃ k : ℤ, X 1 w = d*(k:ℝ)) :
      Pi univ < ⊤ ∧ Pi {x | ∀ k : ℤ, x ≠ d*(k:ℝ)} = 0 := by
    classical
    let θ : ℝ := 2*Real.pi/d
    have hθp : 0 < θ := by positivity
    have hθd : θ*d = 2*Real.pi := div_mul_cancel₀ _ hd.ne'
    have hPhase (x : ℝ) : Real.cos (θ*x) = 1 ↔ ∃ k : ℤ, x = d*(k:ℝ) := by
      rw [Real.cos_eq_one_iff]
      constructor
      · rintro ⟨k,hk⟩
        refine ⟨k,?_⟩
        have he' : θ*x = θ*(d*(k:ℝ)) := calc
          θ*x = (k:ℝ)*(2*Real.pi) := hk.symm
          _ = (k:ℝ)*(θ*d) := by rw [hθd]
          _ = _ := by ring
        exact (mul_left_cancel₀ hθp.ne' he')
      · rintro ⟨k,rfl⟩
        exact ⟨k, calc
          (k:ℝ)*(2*Real.pi) = (k:ℝ)*(θ*d) := by rw [hθd]
          _ = θ*(d*(k:ℝ)) := by ring⟩
    have he (x : ℝ) : (Complex.exp (Complex.I * ↑(θ*x))).re = Real.cos (θ*x) := by
      rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero]
    have hh (x : ℝ) (hx : Real.cos (θ*x) = 1) : Complex.exp (Complex.I * ↑(θ*x)) = 1 := by
      have hs : Real.sin (θ*x) = 0 := by
        have heq := Real.sin_sq_add_cos_sq (θ*x)
        rw [hx] at heq
        nlinarith
      rw [mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,hx,hs]
      simp
    have hChar : (∫ w, Complex.exp (Complex.I * ↑(θ * X 1 w)) ∂P) = 1 := by
      calc
        _ = ∫ _ : Ω, (1:ℂ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hLat] with w hw
          exact hh _ ((hPhase _).mpr hw)
        _ = 1 := by simp
    let j (x : ℝ) : ℂ := Complex.exp (Complex.I * ↑(θ*x)) - 1 -
           if |x| < 1 then Complex.I * ↑(θ*x) else 0
    let Z : ℂ := Complex.I * ↑(b*θ) - ↑((σ:ℝ) * θ^2 / 2 : ℝ) + ∫ x, j x ∂Pi
    have hExp : Complex.exp Z = 1 := by
      have h := (hT.2.2.2 1 θ).symm.trans hChar
      simpa only [NNReal.coe_one,Complex.ofReal_one,one_mul,j,Z] using h
    have hR : Z.re = 0 := by
      have hC := congrArg norm hExp
      rw [Complex.norm_exp,norm_one,← Real.exp_zero] at hC
      exact Real.exp_injective hC
    let f (x : ℝ) := 1 - Real.cos (θ*x)
    have hJ (x : ℝ) : (j x).re = -f x := by
      by_cases hx : |x| < 1
      · simp only [j, hx, if_true, Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, he, f]
        ring
      · simp only [j, hx, if_false, Complex.sub_re, Complex.one_re, Complex.zero_re, sub_zero, he, f]
        ring
    have hiJ : Integrable j Pi := hT.2.2.1 θ
    have hfI : Integrable f Pi := by
      have hji : Integrable (fun x => (j x).re) Pi := Complex.reCLM.integrable_comp hiJ
      have heq : f = (fun x => -(j x).re) := funext fun x => by rw [hJ]; simp
      rw [heq]
      exact hji.neg
    have hRj : (∫ x, j x ∂Pi).re = -(∫ x, f x ∂Pi) := by
      have hj := integral_re hiJ
      change (∫ x, (j x).re ∂Pi) = (∫ x, j x ∂Pi).re at hj
      rw [← hj]
      simp_rw [hJ,integral_neg]
    have hSum : (σ:ℝ)*θ^2/2 + (∫ x, f x ∂Pi) = 0 := by
      change (Complex.I * ↑(b*θ) - ↑((σ:ℝ)*θ^2/2 : ℝ) + ∫ x,j x ∂Pi).re = 0 at hR
      simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,Complex.ofReal_re,mul_zero,mul_one,sub_zero,zero_sub,hRj] at hR
      linarith
    have hNonnegative (x : ℝ) : 0 ≤ f x := sub_nonneg.mpr (Real.cos_le_one _)
    have hfz : (∫ x, f x ∂Pi) = 0 := by
      have a : 0 ≤ (σ:ℝ)*θ^2/2 := by positivity
      have hfi0 : 0 ≤ ∫ x, f x ∂Pi := integral_nonneg (fun x => hNonnegative x)
      linarith
    have hLz : (∫⁻ x, ENNReal.ofReal (f x) ∂Pi) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall hNonnegative),hfz,ENNReal.ofReal_zero]
    have hm : Measurable (fun x => ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.const_mul _)))
    have hPi : ∀ᵐ x ∂Pi, ∃ k : ℤ, x = d*(k:ℝ) := by
      filter_upwards [(lintegral_eq_zero_iff hm).mp hLz] with x hx
      apply (hPhase x).mp
      have hfx : f x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hNonnegative x)
      dsimp [f] at hfx
      linarith
    have hDzero : Pi {x | ∀ k : ℤ, x ≠ d*(k:ℝ)} = 0 := by
      simpa only [not_exists] using ae_iff.mp hPi
    have h0 : ∀ᵐ x ∂Pi, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, setOf_eq_eq_singleton] using hT.1
    have hBound : ∀ᵐ x ∂Pi, (ENNReal.ofReal (min 1 (d^2))) ≤ ENNReal.ofReal (min 1 (x^2)) := by
      filter_upwards [hPi,h0] with x hx hx0
      obtain ⟨k,rfl⟩ := hx
      have hk : k ≠ 0 := by
        intro he; exact hx0 (by simp [he])
      have hkabs : (1:ℤ) ≤ |k| := by
        by_cases h : 0 ≤ k
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg (lt_of_not_ge h)]; omega
      have hkabsR : (1:ℝ) ≤ (|(k:ℝ)|) := by exact_mod_cast hkabs
      have hx : d ≤ |d*(k:ℝ)| := by
        rw [abs_mul,abs_of_pos hd]
        nlinarith
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by nlinarith [sq_abs (d*(k:ℝ)),abs_nonneg (d*(k:ℝ))]))
    have hFin0 := (lintegral_mono_ae hBound).trans_lt hT.2.1
    rw [lintegral_const] at hFin0
    have hcp : 0 < ENNReal.ofReal (min 1 (d^2)) := ENNReal.ofReal_pos.mpr (by positivity)
    refine ⟨lt_top_iff_ne_top.mpr ?_,hDzero⟩
    intro hp
    rw [hp,ENNReal.mul_top hcp.ne'] at hFin0
    exact (lt_irrefl _ hFin0)
  classical
  intro d hd hD
  let G : AddSubgroup ℝ :=
    { carrier := {x | ∃ k : ℤ, x = d*(k:ℝ)}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨k,rfl⟩ ⟨l,rfl⟩
        exact ⟨k+l,by rw [Int.cast_add,mul_add]⟩
      neg_mem' := by
        rintro x ⟨k,rfl⟩
        exact ⟨-k,by simp⟩ }
  let D := (G : Set ℝ)ᶜ
  have hDmeas : MeasurableSet D := by
    have he : D = ⋂ k : ℤ, ({d*(k:ℝ)} : Set ℝ)ᶜ := by
      ext x
      simp [D,G]
    rw [he]
    exact MeasurableSet.iInter fun k => (measurableSet_singleton _).compl
  have hG : MeasurableSet (G : Set ℝ) := by simpa [D] using hDmeas.compl
  have hDU : U D = 0 := by
    have hDeq : D = {x | ∀ k : ℤ, x ≠ (k:ℝ)*d} := by
      ext x
      change (¬ ∃ k : ℤ, x = d*(k:ℝ)) ↔ (∀ k : ℤ, x ≠ (k:ℝ)*d)
      simp only [not_exists,mul_comm]
    rw [hDeq]
    exact hD
  obtain ⟨J,hJ,hJ0,hUpper,hDom⟩ := measurableRawPathSupremumFunctionalV1
  let I (w : Ω) (t : NNReal) := X t w
  let Jf (w : Ω) (t : NNReal) := X (1+t) w-X 1 w
  let Ia (w : Ω) (t : NNReal) := X (min 1 t) w
  let M := J ∘ I
  let A := J ∘ Ia
  let B (w : Ω) := X 1 w
  let Y := J ∘ Jf
  have hM : Measurable M := hJ.comp (measurable_pi_iff.mpr hX.1)
  have hYf : Measurable Jf := measurable_pi_iff.mpr fun t => (hX.1 _).sub (hX.1 _)
  have hYm : Measurable Y := hJ.comp hYf
  have hBound := levyDownwardPathsAreBoundedAboveAllTimesV1 P X hX hDown
  have hGeom : ∀ᵐ w ∂P, (∀ t : NNReal, X t w ≤ M w) ∧ M w = max (A w) (B w+Y w) := by
    filter_upwards [hBound,hX.2.2.2.2] with w hbw hw
    have hi : ∀ t : NNReal, ContinuousWithinAt (I w) (Ici t) t := fun t => (hw t).1
    have hIa (t : NNReal) : ContinuousWithinAt (Ia w) (Ici t) t := by
      apply ((hw (min 1 t)).1.comp (continuous_const.min continuous_id).continuousWithinAt)
      intro z hz
      change min (1:NNReal) t ≤ min 1 z
      have hz' : t ≤ z := hz
      exact min_le_min le_rfl hz' 
    have hJf (t : NNReal) : ContinuousWithinAt (Jf w) (Ici t) t := by
      have hh := (hw (1+t)).1.comp (continuous_const.add continuous_id).continuousWithinAt
        (show MapsTo (fun z : NNReal => 1+z) (Ici t) (Ici (1+t)) from fun z hz => by
          change (1:NNReal)+t ≤ 1+z
          have hz' : t ≤ z := hz
          gcongr)
      exact hh.sub continuousWithinAt_const
    obtain ⟨c,hc,hcw⟩ := hbw
    have hI := hDom (I w) hi ⟨c,hc,hcw⟩
    have hA := hDom (Ia w) hIa ⟨c,hc,fun t => hcw _⟩
    have hY := hDom (Jf w) hJf ⟨max 0 (c-X 1 w),le_max_left _ _,fun t =>
      (sub_le_sub_right (hcw (1+t)) _).trans (le_max_right _ _)⟩
    refine ⟨hI,le_antisymm ?_ ?_⟩
    · apply hUpper (I w) _ ((hJ0 (Ia w)).trans (le_max_left _ _))
      intro t
      by_cases ht : t ≤ 1
      · have hh := hA t
        change X (min 1 t) w ≤ A w at hh
        rw [min_eq_right ht] at hh
        exact hh.trans (le_max_left _ _)
      · have hh := hY (t-1)
        change X (1+(t-1)) w-X 1 w ≤ Y w at hh
        rw [add_tsub_cancel_of_le (le_of_not_ge ht)] at hh
        exact (show X t w ≤ B w + Y w by dsimp only [B]; linarith).trans (le_max_right _ _)
    · apply max_le
      · exact hUpper (Ia w) (M w) (hJ0 (I w)) fun t => hI (min 1 t)
      · have hboundY : Y w ≤ M w - B w := hUpper (Jf w) _ (sub_nonneg.mpr (hI 1))
          (fun t => sub_le_sub_right (hI (1+t)) _)
        linarith
  have hP (x : ℝ) (hx : 0 ≤ x) : ∀ᵐ w ∂P,
      (Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w ↔ x < M w) := by
    filter_upwards [hGeom,hX.2.1] with w hw hz
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
    constructor
    · intro hp
      have hn : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}.Nonempty := by
        by_contra! he
        rw [he,image_empty,sInf_empty] at hp
        exact hp rfl
      obtain ⟨t,ht⟩ := hn
      exact ht.2.2.trans_le (hw.1 t)
    · intro hm hp
      suffices h : M w ≤ x by exact hm.not_ge h
      apply hUpper (I w) x hx
      intro t
      by_cases ht : t = 0
      · simpa [I,ht,hz] using hx
      · by_contra! hxt
        have hh : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (t : WithTop NNReal) :=
          sInf_le ⟨t,⟨pos_iff_ne_zero.mpr ht,WithTop.coe_lt_top _,hxt⟩,rfl⟩
        rw [hp] at hh
        exact (WithTop.coe_lt_top t).not_ge hh
  have hLaw := (positivePartUltimateMaximumLawFromPassageTailV1 P X M hM hP U q).resolve_right (fun hh => hh hTail)
  have hMD : P.map M D = 0 := by
    have hDs : D ⊆ Ioi (0:ℝ) ∪ Iio 0 := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro hz
        have hxx : x ∉ G := hx
        subst x
        exact hxx G.zero_mem
      rcases lt_or_gt_of_ne hx0 with h|h
      · exact Or.inr h
      · exact Or.inl h
    have hNeg : P.map M (Iio (0:ℝ)) = 0 := by
      rw [Measure.map_apply hM measurableSet_Iio]
      have he : M ⁻¹' Iio (0:ℝ) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun w hw => (not_lt_of_ge (hJ0 (I w))) hw
      rw [he,measure_empty]
    have hT0 : P.map M (D ∩ Ioi (0:ℝ)) = 0 := by
      rw [← Measure.restrict_apply hDmeas,hLaw,Measure.restrict_apply hDmeas,
        Measure.smul_apply,smul_eq_mul]
      have hh := measure_mono_null (Set.inter_subset_left : D ∩ Ioi (0:ℝ) ⊆ D) hDU
      rw [hh,mul_zero]
    have hs : D ⊆ (D ∩ Ioi (0:ℝ)) ∪ Iio 0 := by
      intro x hx
      exact (hDs hx).elim (fun hp => Or.inl ⟨hx,hp⟩) Or.inr
    exact measure_mono_null hs (measure_union_null hT0 hNeg)
  have hMlat : ∀ᵐ w ∂P, M w ∈ G := by
    rw [ae_iff]
    change P (M ⁻¹' D) = 0
    rw [← Measure.map_apply hM hDmeas]
    exact hMD
  have hShift : P.map Jf = P.map I := Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX 1
  have hYLaw : P.map Y = P.map M := by
    rw [show Y = J ∘ Jf from rfl,show M = J ∘ I from rfl,
      ← Measure.map_map hJ hYf,← Measure.map_map hJ (measurable_pi_iff.mpr hX.1),hShift]
  have hYlat : ∀ᵐ w ∂P, Y w ∈ G := by
    rw [ae_iff]
    change P (Y ⁻¹' D) = 0
    rw [← Measure.map_apply hYm hDmeas,hYLaw]
    exact hMD
  have hUpperSupport := cramerUnitMeanAndDownwardDriftForceUnboundedUpperSupportV1 P X hX hDown ν hν hOne
  have hYPos (R : ℝ) : 0 < P {w | R < Y w} := by
    obtain ⟨n,hn⟩ := hUpperSupport R
    change 0 < P (Y ⁻¹' Ioi R)
    rw [← Measure.map_apply hYm measurableSet_Ioi,hYLaw,Measure.map_apply hM measurableSet_Ioi]
    exact hn.trans_le (measure_mono_ae (hGeom.mono fun w hw ht => ht.trans_le (hw.1 (n:NNReal))))
  have hAB : Measurable[PerfCorrMSQ.natFiltr X 1] (fun w => (A w,B w)) := by
    have hEval (t : NNReal) (ht : t ≤ 1) : Measurable[PerfCorrMSQ.natFiltr X 1] (X t) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le t ht le_rfl)
    have hIaM : Measurable[PerfCorrMSQ.natFiltr X 1] Ia := by
      letI : MeasurableSpace Ω := PerfCorrMSQ.natFiltr X 1
      exact measurable_pi_iff.mpr (fun t => hEval (min 1 t) (min_le_left _ _))
    have hA' : Measurable[PerfCorrMSQ.natFiltr X 1] A := hJ.comp hIaM
    have hB' : Measurable[PerfCorrMSQ.natFiltr X 1] B := hEval 1 le_rfl
    exact hA'.prodMk hB' 
  have hind : IndepFun (fun w => (A w,B w)) Jf P := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro E L hE hL
    have h := Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX 1
      ((fun w => (A w,B w)) ⁻¹' E) (hAB hE)
    change (P.restrict ((fun w => (A w,B w)) ⁻¹' E)).map Jf =
      _ at h
    rw [← hShift] at h
    have hh := congrArg (fun m : Measure (NNReal → ℝ) => m L) h
    rw [Measure.map_apply hYf hL,Measure.restrict_apply (hYf hL),
      Measure.smul_apply,smul_eq_mul,Measure.map_apply hYf hL] at hh
    simpa only [Set.inter_comm] using hh
  have hYY : IndepFun (fun w => (A w,B w)) Y P := hind.comp measurable_id hJ
  have hAELat : ∀ᵐ w ∂P, B w ∈ G :=
    runningSupremumSubgroupForcesPositionSubgroupFromUnboundedRestartsV1 P G hG A B (fun _ => Y)
      (fun _ => hYY) (fun R => ⟨0,hYPos R⟩) (fun _ => by
        filter_upwards [hYlat,hMlat,hGeom] with w hy hm hw
        exact ⟨hy,hw.2 ▸ hm⟩)
  obtain ⟨hf,hz⟩ := latticeAtUnitTimeForcesFiniteLevyMeasureOnLatticeV1 P X b sigma2 Pi hT d hd hAELat
  exact (hNL hf d hd).ne' hz
