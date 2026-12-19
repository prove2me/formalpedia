-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_F_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:05.495812+00:00
-- url     : https://prove2.me/submissions/76f7a956-6f32-4daa-90cf-c887ae3931c6

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem sideBase (s : Side) : sideFilter s = 𝓝[halfLine s] (0:ℝ) := by cases s <;> rfl

private theorem sideMeas (s : Side) : MeasurableSet (halfLine s) := by
  cases s; exact measurableSet_Ioi; exact measurableSet_Iio

private theorem sideScale (s : Side) {u h : ℝ} (hh : 0 < h) :
    h*u ∈ halfLine s ↔ u ∈ halfLine s := by
  cases s
  · exact mul_pos_iff_of_pos_left hh
  · change h * u < 0 ↔ u < 0
    exact ⟨fun hu => lt_of_not_ge fun h' => hu.not_ge (mul_nonneg hh.le h'), mul_neg_of_pos_of_neg hh⟩

private theorem oneSide {s : Side} {A : ℝ → ℝ} (hl : HasSideLim s A) :
    Tendsto A (sideFilter s) (𝓝 (sideLim s A)) := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  obtain ⟨L,h⟩ := hl
  rw [sideLim,h.limUnder_eq]; exact h

private theorem nearSide {s : Side} (he : 0 < ε) : ∀ᶠ t in sideFilter s, t ∈ sideInt s ε := by
  cases s
  · exact Ioo_mem_nhdsGT he
  · exact Ioo_mem_nhdsLT (neg_lt_zero.mpr he)

private theorem sideSupport {s : Side} {p : ℝ → Prop} (hp : ∀ᶠ t in sideFilter s, p t)
    (hc : 0 < c) (R : ℝ) : ∀ᶠ n in atTop, ∀ u ∈ halfLine s, |u| ≤ R → p (bwSeq c n * u) := by
  rw [sideBase] at hp
  obtain ⟨S,hS,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hh := bandwidth hc
  have hs := (show Tendsto (fun n => bwSeq c n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hs,hh.eventually self_mem_nhdsWithin] with n hn hh' u hu hR
  change 0 < bwSeq c n at hh'
  apply hsub
  refine ⟨hrS ?_,(sideScale s hh').mpr hu⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hh']
  exact (mul_le_mul_of_nonneg_left hR hh'.le).trans_lt hn

private theorem kernelShape (hk : Assumption8 K) {ξ : ℝ} (hξ : 0 < ξ) (i : Coord q) :
    Measurable (coordKernel K ξ i) ∧ ∃ R C : ℝ,
      (∀ u, R < |u| → coordKernel K ξ i u = 0) ∧ (∀ u, |coordKernel K ξ i u| ≤ C) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hK := hk.2.2.2.2.2
  let b := if i.isB then ξ else 1
  have hb : 0 < b := by unfold b; split <;> positivity
  have h : coordKernel K ξ i = fun u => K (b*u) * (b*u)^i.pow := by
    ext u; unfold coordKernel b; split <;> simp
  rw [h]
  refine ⟨by fun_prop, R/b, |C| * |R|^i.pow, ?_, ?_⟩
  · intro u hu
    change K (b*u) * (b*u)^i.pow = 0
    rw [hR (b*u) (by rw [abs_mul,abs_of_pos hb,mul_comm]; exact (div_lt_iff₀ hb).mp hu),zero_mul]
  · intro u
    change |K (b*u) * (b*u)^i.pow| ≤ _
    by_cases hr : R < |b*u|
    · rw [hR _ hr,zero_mul,abs_zero]; positivity
    rw [abs_mul,abs_pow,abs_of_nonneg (hk.1 _)]
    exact mul_le_mul ((hC _).trans (le_abs_self _))
      (pow_le_pow_left₀ (abs_nonneg _) ((le_of_not_gt hr).trans (le_abs_self _)) _)
      (by positivity) (by positivity)

private def scoreResidual (O : Design q) (g : ℝ → ℝ) (γ : Vec q) (i : Coord q) (t : ℝ) (y : Mark q) : ℝ :=
  (match i.wRes with | none => Design.epsY g γ t y | some j => O.epsW j t y) *
  (match i.zIdx with | none => 1 | some j => y.2.2.1 j)

private def valid (i : Coord q) := i.wRes = none ∨ i.zIdx = none

private theorem cm (O : Design q) (g : ℝ → ℝ) (γ : Vec q) (i j : Coord q) (t : ℝ) :
    O.coordMoment g γ i j t = O.condE (fun y => scoreResidual O g γ i t y * scoreResidual O g γ j t y) (O.dstar+t) := by
  unfold Design.coordMoment scoreResidual; congr 1; ext y
  exact (show ∀ a b c d : ℝ, a*b*c*d = a*c*(b*d) by intros; ring) _ _ _ _

private theorem residualSq {g : Side → ℝ → ℝ} {γ : Side → Vec q} (h7 : O.Assumption7 ε g γ)
    (s : Side) (i : Coord q) (hv : valid i) (t : ℝ) (ht : t ∈ sideInt s ε) :
    Integrable (fun y => scoreResidual O (g s) (γ s) i t y ^ 2) (O.obs (O.dstar+t)) := by
  obtain ⟨ζ,hζ,M,hM⟩ := h7.2.2.2
  unfold scoreResidual
  cases hw : i.wRes with
  | none =>
    cases hz : i.zIdx with
    | none =>
      simp only [mul_one]
      obtain ⟨a,ha,hb⟩ := (h7.2.1 s).1.2
      by_contra hn
      have h := hb _ ht
      rw [Design.sigma2Y,Design.condE,integral_undef hn] at h
      exact ha.not_ge h
    | some j =>
      have hm : Measurable (fun y : Mark q => y.2.2.1 j * Design.epsY (g s) (γ s) t y) := by
        unfold Design.epsY dotProduct; fun_prop
      have h := integrable_norm_rpow_of_le hm.aestronglyMeasurable
        (show 0 ≤ (2:ℝ) by norm_num) (show 0 ≤ 2+ζ by positivity) (by linarith)
        (by simpa only [Real.norm_eq_abs] using! (hM s t ht j).2.2.1 : Integrable _ (O.obs (O.dstar+t)))
      simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,mul_comm] using h
  | some j =>
    have hz : i.zIdx = none := hv.resolve_left (by simp [hw])
    rw [hz]
    simp only [mul_one]
    obtain ⟨a,ha,hb⟩ := ((h7.2.1 s).2.1 j).2
    by_contra hn
    have h := hb _ ht
    rw [Design.sigma2W,Design.condE,integral_undef hn] at h
    exact ha.not_ge h

private theorem residualMeas (O : Design q) {g : ℝ → ℝ} (hm : Measurable g) (γ : Vec q) (i : Coord q) :
    Measurable (fun o : Obs q => scoreResidual O g γ i (o.1-O.dstar) o.2) := by
  have hμ (j : Fin q) : Measurable (O.muW j) := by
    have hw : Measurable (fun y : Mark q => y.2.1 j) := by fun_prop
    exact (hw.stronglyMeasurable.integral_kernel (κ := O.obs)).measurable.comp
      (measurable_const.add measurable_id)
  unfold scoreResidual
  cases i.wRes <;> cases i.zIdx <;> simp only [Design.epsY,Design.epsW,dotProduct] <;> fun_prop

private theorem localVersion {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)} {ch cb : ℝ}
    {g : Side → ℝ → ℝ} {γ : Side → Vec q}
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ∀ᶠ t in sideFilter s, G t = g s t := by
  obtain ⟨hp,hm,hp',hm',heq⟩ := hc.a5
  let h := match s with | .plus => hp | .minus => hm
  have hh : Measurable (fun x : ℝ × Vec q => h x.1 x.2) := by
    cases s; exact hp'.1; exact hm'.1
  let F := fun p : Obs q => h (p.1-O.dstar) p.2.2.1 - p.2.2.1 ⬝ᵥ γ s
  have hf : Measurable F := by
    unfold F dotProduct
    exact (hh.comp (show Measurable (fun p : Obs q => (p.1-O.dstar,p.2.2.1)) by fun_prop)).sub (by fun_prop)
  refine ⟨fun t => ∫ y, F (O.dstar+t,y) ∂O.obs (O.dstar+t),
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := O.obs)).measurable.comp
      (measurable_const.add measurable_id), ?_⟩
  filter_upwards [nearSide hc.eps_pos] with t ht
  let d := O.dstar+t
  have hd : d-M.dstar = t := by unfold d; rw [hc.gen.1,add_sub_cancel_left]
  have hh' : ∀ᵐ w ∂M.lawW_D d, h t w = g s t + w ⬝ᵥ γ s := by
    cases s with
    | plus =>
      have hi : d ∈ Dplus M.dstar ε := by
        change t ∈ Ioo 0 ε at ht; exact ⟨sub_pos.mp (hd.symm ▸ ht.1), by linarith [ht.2]⟩
      simpa only [hd] using! heq.1 d hi
    | minus =>
      have hi : d ∈ Dminus M.dstar ε := by
        change t ∈ Ioo (-ε) 0 at ht; constructor <;> linarith [ht.1,ht.2]
      simpa only [hd] using! heq.2 d hi
  have hmap : (O.obs d).map (fun y => y.2.1) = M.lawW_D d := by
    let J := fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)
    have hj : AEMeasurable J (M.lawD d) := AEMeasurable.of_map_ne_zero (by
      rw [show (M.lawD d).map J = O.obs d from (hc.gen.2 d).symm]
      exact IsProbabilityMeasure.ne_zero _)
    rw [hc.gen.2 d, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hj]; rfl
  rw [← hmap] at hh'
  have ht' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) hh'
  calc
    _ = ∫ _ : Mark q, g s t ∂O.obs d := by
      apply integral_congr_ae
      filter_upwards [ht'] with y hy
      simp only [F,add_sub_cancel_left,hy,add_sub_cancel_right]
    _ = _ := by simp

private theorem smoothKernel (O : Design q) (s : Side) (hc : 0 < c)
    (hl : O.MeanLimits) (H : ℝ → ℝ) (hm : Measurable H) (R C : ℝ)
    (hr : ∀ u, R < |u| → H u = 0) (hb : ∀ u, |H u| ≤ C)
    (F : Obs q → ℝ) (hF : Measurable F) (D : ℝ)
    (hi : ∀ᶠ t in sideFilter s, Integrable (fun y => F (O.dstar+t,y)) (O.obs (O.dstar+t)) ∧
      (∫ y, |F (O.dstar+t,y)| ∂O.obs (O.dstar+t)) ≤ D)
    (L : ℝ) (ht : Tendsto (fun t => ∫ y, F (O.dstar+t,y) ∂O.obs (O.dstar+t)) (sideFilter s) (𝓝 L)) :
    Tendsto (fun n => (bwSeq c n)⁻¹ * ∫ o : Obs q,
      (halfLine s).indicator H ((o.1-O.dstar)/bwSeq c n) * F o ∂O.law)
      atTop (𝓝 (O.fSide s * (∫ u in halfLine s, H u) * L)) := by
  let := lawD_prob O
  let A := fun d => ∫ y, F (d,y) ∂O.obs d
  have hA : Measurable A := hF.stronglyMeasurable.integral_kernel_prod_right'.measurable
  let W := fun n d => (halfLine s).indicator H ((d-O.dstar)/bwSeq c n)
  have hw (n d) : |W n d| ≤ C := by
    have h := (abs_nonneg _).trans (hb 0)
    unfold W
    by_cases hu : (d-O.dstar)/bwSeq c n ∈ halfLine s
    · rw [indicator_of_mem hu]; exact hb _
    · rw [indicator_of_notMem hu,abs_zero]; exact h
  have hh := bandwidth hc
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => W n o.1 * F o) O.law := by
    filter_upwards [sideSupport hi hc R,hp] with n hn hp'
    have hmeas : Measurable (fun o : Obs q => W n o.1 * F o) :=
      ((hm.indicator (sideMeas s)).comp (by fun_prop)).mul hF
    have hloc (d : ℝ) (hd : W n d ≠ 0) : Integrable (fun y => F (d,y)) (O.obs d) ∧
        (∫ y, |F (d,y)| ∂O.obs d) ≤ D := by
      let u := (d-O.dstar)/bwSeq c n
      have hu : u ∈ halfLine s := by
        by_contra h; exact hd (indicator_of_notMem h _)
      have hR : |u| ≤ R := by
        by_contra! h; exact hd ((indicator_of_mem hu _).trans (hr _ h))
      have h := hn u hu hR
      rw [show O.dstar + bwSeq c n * u = d by unfold u; rw [mul_div_cancel₀ _ hp'.ne']; ring] at h
      exact h
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun d => ?_
      change Integrable (fun y => W n d * F (d,y)) _
      by_cases hd : W n d = 0
      · simp [hd]
      · exact (hloc d hd).1.const_mul _
    · refine (integrable_const (C * |D|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      refine Eventually.of_forall fun d => ?_
      change ‖∫ y, ‖W n d * F (d,y)‖ ∂O.obs d‖ ≤ _
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      have hc' := (abs_nonneg _).trans (hw n d)
      by_cases hd : W n d = 0
      · rw [hd,abs_zero,zero_mul]; positivity
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul (hw n d) ((hloc d hd).2.trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) hc'
  let V := fun n u => H u * (O.fD (O.dstar + bwSeq c n*u) * A (O.dstar + bwSeq c n*u))
  have heq : (fun n => ∫ u in halfLine s, V n u) =ᶠ[atTop]
      (fun n => (bwSeq c n)⁻¹ * ∫ o : Obs q, W n o.1 * F o ∂O.law) := by
    filter_upwards [hi',hp] with n hn hp'
    rw [Design.law, Measure.integral_compProd hn]
    simp only [integral_const_mul]
    rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
    let G := fun t => O.fD (O.dstar+t) * (W n (O.dstar+t) * A (O.dstar+t))
    have sc := Measure.integral_comp_mul_left G (bwSeq c n)
    rw [abs_of_pos (inv_pos.mpr hp'),smul_eq_mul] at sc
    conv_rhs => rw [← integral_add_left_eq_self _ O.dstar]
    change _ = (bwSeq c n)⁻¹ * ∫ t, G t
    rw [← sc, ← integral_indicator (sideMeas s)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [G,V,W,add_sub_cancel_left,mul_div_cancel_left₀ _ hp'.ne']
    by_cases hu : u ∈ halfLine s
    · rw [indicator_of_mem hu,indicator_of_mem hu]; ring
    · rw [indicator_of_notMem hu,indicator_of_notMem hu]; ring
  apply Tendsto.congr' heq
  let B := (Icc (-|R|) |R|).indicator (fun _ : ℝ => |C| * ((|O.fSide s| + 1)*|D|))
  have hib : Integrable B volume := by
    unfold B; rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
  have hfd := oneSide (hl s).1
  have hdf : ∀ᶠ t in sideFilter s, |O.fD (O.dstar+t)| < |O.fSide s| + 1 :=
    hfd.abs.eventually (gt_mem_nhds (by change |O.fSide s| < |O.fSide s| + 1; linarith))
  have he : O.fSide s * (∫ u in halfLine s, H u) * L = ∫ u in halfLine s, H u * (O.fSide s * L) := by
    rw [integral_mul_const]; ring
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hib.integrableOn ?_
  · have hd := O.fD_measurable
    exact Eventually.of_forall fun n => (show Measurable (V n) by unfold V; fun_prop).aestronglyMeasurable
  · filter_upwards [sideSupport (hi.and hdf) hc R] with n hn
    filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    by_cases h : |u| ≤ R
    · have hmem := abs_le.mp (h.trans (le_abs_self _))
      have hx := hn u hu h
      have hA' : |A (O.dstar + bwSeq c n*u)| ≤ D := abs_integral_le_integral_abs.trans hx.1.2
      unfold B V
      rw [indicator_of_mem (show u ∈ Icc (-|R|) |R| from hmem)]
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((hb u).trans (le_abs_self _)) (mul_le_mul hx.2.le (hA'.trans (le_abs_self _))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp only [V,hr u (lt_of_not_ge h),zero_mul,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    have htu : Tendsto (fun n => bwSeq c n * u) atTop (sideFilter s) := by
      rw [sideBase]
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using (sideScale s hn).mpr hu
    exact (((hfd.mul ht).comp htu).const_mul (H u))

set_option maxHeartbeats 800000 in
private theorem entryLimit {g : Side → ℝ → ℝ} {γ : Side → Vec q} {ch cb : ℝ}
    (O : Design q) (hk : Assumption8 K) (hch : 0 < ch) (hcb : 0 < cb)
    (he : 0 < ε) (h7 : O.Assumption7 ε g γ) (hl : O.MeanLimits)
    (s : Side) (i j : Coord q) (hvi : valid i) (hvj : valid j)
    (hii : HasSideLim s (O.coordMoment (g s) (γ s) i i))
    (hjj : HasSideLim s (O.coordMoment (g s) (γ s) j j))
    (hij : HasSideLim s (O.coordMoment (g s) (γ s) i j))
    (hv : ∃ G : ℝ → ℝ, Measurable G ∧ ∀ᶠ t in sideFilter s, G t = g s t) :
    Tendsto (fun n : ℕ => (bwSeq ch n)⁻¹ * ∫ o,
      (tuningAt K O.dstar ch cb n).scoreCoord s i (O.residY (g s) (γ s)) O.residW o *
      (tuningAt K O.dstar ch cb n).scoreCoord s j (O.residY (g s) (γ s)) O.residW o ∂O.law) atTop
      (𝓝 (O.fSide s * (∫ u in halfLine s, coordKernel K (ch/cb) i u * coordKernel K (ch/cb) j u) *
        sideLim s (O.coordMoment (g s) (γ s) i j))) := by
  let ξ := ch/cb
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨hmi,R,C,hr,hb⟩ := kernelShape hk hξ i
  obtain ⟨hmj,_,D,_,hd⟩ := kernelShape hk hξ j
  let H := fun u => coordKernel K ξ i u * coordKernel K ξ j u
  have hR (u) (hu : R < |u|) : H u = 0 := by simp [H,hr _ hu]
  have hB (u) : |H u| ≤ C * D := by
    rw [show H u = _ * _ from rfl,abs_mul]
    exact mul_le_mul (hb u) (hd u) (abs_nonneg _) ((abs_nonneg _).trans (hb u))
  obtain ⟨G,hm,hg⟩ := hv
  let F := fun o : Obs q => scoreResidual O G (γ s) i (o.1-O.dstar) o.2 *
    scoreResidual O G (γ s) j (o.1-O.dstar) o.2
  let r := fun k => scoreResidual O (g s) (γ s) k
  have hres (k : Coord q) (t : ℝ) (ht : G t = g s t) (y : Mark q) :
      scoreResidual O G (γ s) k t y = r k t y := by
    unfold r scoreResidual; cases k.wRes <;> simp [Design.epsY,ht]
  have hF : Measurable F := (residualMeas O hm _ _).mul (residualMeas O hm _ _)
  have ht : Tendsto (fun t => ∫ y, F (O.dstar+t,y) ∂O.obs (O.dstar+t)) (sideFilter s)
      (𝓝 (sideLim s (O.coordMoment (g s) (γ s) i j))) := by
    refine (oneSide hij).congr' ?_
    filter_upwards [hg] with t ht
    simp only [cm,F,add_sub_cancel_left,hres _ t ht,Design.condE,r]
  let m := fun k => O.coordMoment (g s) (γ s) k k
  let B := sideLim s (m i) + sideLim s (m j) + 1
  have hlim : Tendsto (fun t => m i t + m j t) (sideFilter s) (𝓝 (sideLim s (m i) + sideLim s (m j))) :=
    (oneSide hii).add (oneSide hjj)
  have hi : ∀ᶠ t in sideFilter s, Integrable (fun y => F (O.dstar+t,y)) (O.obs (O.dstar+t)) ∧
      (∫ y, |F (O.dstar+t,y)| ∂O.obs (O.dstar+t)) ≤ B := by
    filter_upwards [hg,nearSide he,hlim.eventually (gt_mem_nhds (show sideLim s (m i) + sideLim s (m j) < B by
      unfold B; linarith))] with t ht hmem hbound
    simp only [F,add_sub_cancel_left,hres _ t ht]
    have hi : Integrable (fun y => r i t y ^ 2) (O.obs (O.dstar+t)) := residualSq h7 s i hvi t hmem
    have hj : Integrable (fun y => r j t y ^ 2) (O.obs (O.dstar+t)) := residualSq h7 s j hvj t hmem
    have hle (y : Mark q) : |r i t y * r j t y| ≤ r i t y ^ 2 + r j t y ^ 2 := by
      apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (r i t y + r j t y),sq_nonneg (r i t y - r j t y)]
    have hfm : Measurable (fun y => r i t y * r j t y) := by
      simpa only [Function.comp_def,F,add_sub_cancel_left,hres _ t ht] using
        hF.comp (show Measurable (fun y : Mark q => (O.dstar+t,y)) by fun_prop)
    have hint := (hi.add hj).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hle _)
    refine ⟨hint, (integral_mono hint.abs (hi.add hj) hle).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hi hj]
    change m i t + m j t < B at hbound
    simpa only [m,cm,Design.condE,r,sq] using hbound.le
  refine (smoothKernel O s hch hl H (hmi.mul hmj) R _ hR hB F hF B hi _ ht).congr' ?_
  filter_upwards [sideSupport hg hch R,eventually_gt_atTop 0] with n hn hn'
  have hpos : 0 < bwSeq ch n := by unfold bwSeq; positivity
  congr 1
  apply integral_congr_ae
  have hne : ∀ᵐ o ∂O.law, o.1 ≠ O.dstar := by
    unfold Design.law
    apply Measure.ae_compProd_of_ae_fst _ (measurableSet_singleton _).compl
    unfold Design.lawD
    exact Measure.ae_ne _ _
  filter_upwards [hne] with o ho
  let u := (o.1-O.dstar)/bwSeq ch n
  have hdu : bwSeq ch n * u = o.1-O.dstar := mul_div_cancel₀ _ hpos.ne'
  have hrat : (o.1-O.dstar)/bwSeq cb n = ξ * u := by
    unfold u ξ bwSeq
    have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
    field_simp
  let T := tuningAt K O.dstar ch cb n
  have sc (k : Coord q) : T.scoreCoord s k (O.residY (g s) (γ s)) O.residW o =
      T.sideInd s o.1 * coordKernel K ξ k u * r k (o.1-O.dstar) o.2 := by
    have hw (a : Fin q) : O.residW a o = O.epsW a (o.1-O.dstar) o.2 := rfl
    have hy : O.residY (g s) (γ s) o = Design.epsY (g s) (γ s) (o.1-O.dstar) o.2 := rfl
    simp only [T,Tuning.scoreCoord,Obs.D,tuningAt,coordKernel,r,scoreResidual,hw,hy,Obs.Z]
    cases k.isB <;> simp only [Bool.false_eq_true,if_false,if_true,hrat] <;> unfold u <;>
      exact (show ∀ a b c d e : ℝ, a*b*c*d*e = a*(b*c)*(e*d) by intros; ring) _ _ _ _ _
  rw [sc,sc]
  by_cases hu : u ∈ halfLine s
  · have hs : T.sideInd s o.1 = 1 := by
      have h := (sideScale s hpos).mpr hu
      rw [hdu] at h
      cases s with
      | plus => exact if_pos (sub_pos.mp h).le
      | minus => exact if_pos (sub_neg.mp h)
    rw [hs,indicator_of_mem hu]
    by_cases hru : |u| ≤ R
    · have hh := hn u hu hru
      rw [hdu] at hh
      simp only [F,H,hres _ _ hh]; ring
    · rw [hR u (lt_of_not_ge hru),hr u (lt_of_not_ge hru)]; ring
  · have hs : T.sideInd s o.1 = 0 := by
      have h := mt (sideScale s hpos).mp hu
      rw [hdu] at h
      cases s with
      | plus => exact if_neg (fun hle => h (sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm ho))))
      | minus => exact if_neg (fun hlt => h (sub_neg.mpr hlt))
    rw [hs,indicator_of_notMem hu]; ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) :
    (∀ c c' : XIdxP q, Tendsto (fun n : ℕ => (bwSeq ch n)⁻¹ *
        ∫ o, O.XP (tuningAt K O.dstar ch cb n) g γ o c * O.XP (tuningAt K O.dstar ch cb n) g γ o c' ∂O.law) atTop
      (𝓝 (O.SigmaXP K (ch / cb) g γ c c'))) ∧
    ∀ c c' : XIdxM q, Tendsto (fun n : ℕ => (bwSeq ch n)⁻¹ *
        ∫ o, O.XM (tuningAt K O.dstar ch cb n) g γ o c * O.XM (tuningAt K O.dstar ch cb n) g γ o c' ∂O.law) atTop
      (𝓝 (O.SigmaXM K (ch / cb) g γ c c')) := by
  constructor
  · intro i j
    have hv (k : XIdxP q) : valid (coordP k) := by
      unfold coordP; split <;> simp [valid]
    exact entryLimit O hc.a8 hc.ch_pos hc.cb_pos hc.eps_pos hc.a7 hc.meanLimits Side.plus
      _ _ (hv i) (hv j) (hc.biasLimits.2.1 i i) (hc.biasLimits.2.1 j j) (hc.biasLimits.2.1 i j)
      (localVersion hc _)
  · intro i j
    have hv (k : XIdxM q) : valid (coordM k) := by
      unfold coordM; split <;> simp [valid]
    exact entryLimit O hc.a8 hc.ch_pos hc.cb_pos hc.eps_pos hc.a7 hc.meanLimits Side.minus
      _ _ (hv i) (hv j) (hc.biasLimits.2.2 i i) (hc.biasLimits.2.2 j j) (hc.biasLimits.2.2 i j)
      (localVersion hc _)
