-- Prove2me | solution 1 for PlaceboDiscontinuity.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:06.250362+00:00
-- url     : https://prove2.me/submissions/86d81962-0832-4552-a31b-0c0820dac2f3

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
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (R : ℝ) : ∀ᶠ n in atTop, ∀ u ∈ halfLine s, |u| ≤ R → p (h n * u) := by
  rw [sideBase] at hp
  obtain ⟨S,hS,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hh := hc
  have hs := (show Tendsto (fun n => h n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hs,hh.eventually self_mem_nhdsWithin] with n hn hh' u hu hR
  change 0 < h n at hh'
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

private theorem inD {s : Side} {t : ℝ} (h : t ∈ sideInt s ε) (d : ℝ) :
    d+t ∈ Dnbhd d ε := by
  cases s with
  | plus => exact Or.inr ⟨lt_add_of_pos_right _ h.1,add_lt_add_right h.2 _⟩
  | minus => exact Or.inl ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right h.1 _, add_lt_of_neg_right _ h.2⟩

private def wt (K : ℝ → ℝ) (s : Side) (d h : ℝ) (k : ℕ) (x : ℝ) :=
  (⟨K,d,h,h⟩ : Tuning).wt s h (x,(0 : Mark 0)) * ((x-d)/h)^k

private def sg (s : Side) (k : ℕ) : ℝ := match s with | .plus => 1 | .minus => (-1)^k

private theorem wtAbs (hk : Assumption8 K) (s : Side) (k : ℕ) (d x : ℝ) {h : ℝ} (hp : 0 < h) :
    |wt K s d h k x| = sg s k * wt K s d h k x := by
  have hp' := hk.1 (|x-d| / h)
  simp only [wt,Tuning.wt,Obs.D]
  cases s with
  | plus =>
    by_cases hx : d ≤ x
    · have := sub_nonneg.mpr hx
      simp only [Tuning.sideInd,if_pos hx,sg,one_mul]; exact abs_of_nonneg (by positivity)
    · simp [Tuning.sideInd,hx]
  | minus =>
    by_cases hx : x < d
    · simp only [Tuning.sideInd,if_pos hx,sg,abs_mul,abs_pow,abs_inv,abs_of_pos hp,
        abs_of_nonneg hp',abs_one,abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hx) hp)]; rw [neg_pow]; ring
    · simp [Tuning.sideInd,hx]

private theorem wtMeas (hk : Assumption8 K) (s : Side) (d h : ℝ) (k : ℕ) : Measurable (wt K s d h k) := by
  have hi : Measurable ((⟨K,d,h,h⟩ : Tuning).sideInd s) := by
    cases s
    · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hm := hk.2.2.2.2.2
  exact (((measurable_const.mul hi).mul (hm.comp (show Measurable (fun x : ℝ => |x-d|/h) by fun_prop))).mul (by fun_prop))

private theorem wtBound (hk : Assumption8 K) (s : Side) (k : ℕ) :
    ∃ B : ℝ, ∀ d h x : ℝ, 0 < h → |wt K s d h k x| ≤ B/h := by
  obtain ⟨_,_,C,_,hb⟩ := kernelShape hk one_pos (⟨false,k,none,none⟩ : Coord 0)
  refine ⟨C, fun d h x hp => ?_⟩
  have hc := hb (|x-d|/h)
  change |K _ * (|x-d|/h)^k| ≤ C at hc
  have hi : |(⟨K,d,h,h⟩ : Tuning).sideInd s x| ≤ 1 := by
    cases s <;> simp only [Tuning.sideInd] <;> split <;> simp
  rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ |x-d|/h)] at hc
  simp only [wt,Tuning.wt,Obs.D,abs_mul,abs_pow,abs_div,abs_of_pos hp,abs_inv]
  rw [mul_assoc,mul_assoc,div_eq_inv_mul C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (by positivity) hi).trans hc

private theorem wtLoc (hk : Assumption8 K) (O : Design q) (s : Side) (k : ℕ)
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ d ∂O.lawD, wt K s O.dstar (h n) k d = 0 ∨ d ∈ Dnbhd O.dstar ε := by
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hs := (show Tendsto (fun n => h n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hc).1.mul_const R).eventually (gt_mem_nhds he)
  filter_upwards [hs,hc.eventually self_mem_nhdsWithin] with n hn hp
  change h n * R < ε at hn
  change 0 < h n at hp
  have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD; exact Measure.ae_ne _ _
  filter_upwards [hne] with d hd
  by_cases hi : |d-O.dstar| < ε
  · right; rw [abs_lt] at hi
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact Or.inl ⟨by linarith [hi.1],hlt⟩
    · exact Or.inr ⟨hgt,by linarith [hi.2]⟩
  · have hr : R < |d-O.dstar|/h n := by rw [lt_div_iff₀ hp]; nlinarith
    left; simp [wt,Tuning.wt,Obs.D,hR _ (hr.trans_le (le_abs_self _))]

private theorem wtLimit (O : Design q) (hk : Assumption8 K) (s : Side) (k : ℕ)
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) (hl : O.MeanLimits)
    (A : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (A n))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, |A n d| ≤ N)
    (L : ℝ) (ht : ∀ u ∈ halfLine s, Tendsto (fun n => A n (O.dstar+h n*u)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ d, wt K s O.dstar (h n) k d * A n d ∂O.lawD)
      atTop (𝓝 (O.fSide s * kgam K s k 1 * L)) := by
  obtain ⟨_,R,C,hr,hb'⟩ := kernelShape hk one_pos (⟨false,k,none,none⟩ : Coord 0)
  let H := fun u => K u * u^k
  change ∀ u, R < |u| → H u = 0 at hr
  change ∀ u, |H u| ≤ C at hb'
  have hK := hk.2.2.2.2.2
  obtain ⟨N,hN⟩ := hb
  let V := fun n u => H u * (O.fD (O.dstar + h n*u) * A n (O.dstar + h n*u))
  have hp := hc.eventually self_mem_nhdsWithin
  have heq : (fun n => ∫ u in halfLine s, V n u) =ᶠ[atTop]
      (fun n => ∫ d, wt K s O.dstar (h n) k d * A n d ∂O.lawD) := by
    filter_upwards [hp] with n hn
    change 0 < h n at hn
    rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
    let G := fun t => O.fD (O.dstar+t) * (wt K s O.dstar (h n) k (O.dstar+t) * A n (O.dstar+t))
    have sc : (∫ t, G t) = ∫ u, h n * G (h n*u) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hn), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    conv_rhs => rw [← integral_add_left_eq_self _ O.dstar]
    rw [sc, ← integral_indicator (sideMeas s)]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
    have hsym : K |u| = K u := by rcases le_total 0 u with h | h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,hk.2.1]
    have hside : (⟨K,O.dstar,h n,h n⟩ : Tuning).sideInd s (O.dstar+h n*u) =
        (halfLine s).indicator (fun _ => (1:ℝ)) u := by
      cases s <;> rcases lt_or_gt_of_ne hu with h' | h' <;>
        simp [Tuning.sideInd,halfLine,Set.indicator,h'.not_gt,h',
          show h n * u < 0 ↔ u < 0 from ⟨fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg hn.le h'),mul_neg_of_pos_of_neg hn⟩,
          show 0 ≤ h n * u ↔ 0 ≤ u by exact mul_nonneg_iff_of_pos_left hn]
    simp only [G,V,H,wt,Tuning.wt,Obs.D,hside,add_sub_cancel_left,abs_mul,abs_of_pos hn,
      mul_div_cancel_left₀ _ hn.ne',hsym]
    by_cases hh : u ∈ halfLine s
    · simp only [indicator_of_mem hh]; field_simp
    · simp only [indicator_of_notMem hh]; ring
  apply Tendsto.congr' heq
  let B := (Icc (-|R|) |R|).indicator (fun _ : ℝ => |C| * ((|O.fSide s| + 1)*|N|))
  have hib : Integrable B volume := by
    unfold B; rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
  have hfd := oneSide (hl s).1
  have hdf : ∀ᶠ t in sideFilter s, |O.fD (O.dstar+t)| < |O.fSide s| + 1 :=
    hfd.abs.eventually (gt_mem_nhds (by change |O.fSide s| < |O.fSide s| + 1; linarith))
  have he' : O.fSide s * kgam K s k 1 * L = ∫ u in halfLine s, H u * (O.fSide s * L) := by
    rw [integral_mul_const,kgam]; simp only [H,pow_one,mul_comm (K _)]
    ring
  rw [he']
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hib.integrableOn ?_
  · have hd := O.fD_measurable
    exact Eventually.of_forall fun n => (show Measurable (V n) by unfold V H; fun_prop).aestronglyMeasurable
  · filter_upwards [sideSupport ((nearSide he).and hdf) hc R,hN] with n hn hN'
    filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    by_cases hR : |u| ≤ R
    · have hmem := abs_le.mp (hR.trans (le_abs_self _))
      have hx := hn u hu hR
      unfold B V
      rw [indicator_of_mem (show u ∈ Icc (-|R|) |R| from hmem)]
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((hb' u).trans (le_abs_self _)) (mul_le_mul hx.2.le
        ((hN' _ (inD hx.1 _)).trans (le_abs_self _)) (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp only [V,hr u (lt_of_not_ge hR),zero_mul,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    have htu : Tendsto (fun n => h n * u) atTop (sideFilter s) := by
      rw [sideBase]
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hc).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using (sideScale s hn).mpr hu
    exact (((hfd.comp htu).mul (ht u hu)).const_mul (H u))

private theorem mean_weighted (hk : Assumption8 K) {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε)
    (hl : O.MeanLimits) (s : Side) (k : ℕ) (f : ℕ → Mark q → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n d, d ∈ Dnbhd O.dstar ε → Integrable (f n) (O.obs d))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |f n y|) d ≤ N)
    (L : ℝ) (ht : ∀ u ∈ halfLine s, Tendsto (fun n => O.condE (f n) (O.dstar + h n * u)) atTop (𝓝 L)) :
    (∀ᶠ n in atTop, Integrable (fun o : Obs q => wt K s O.dstar (h n) k o.D * f n o.2) O.law) ∧
    Tendsto (fun n => ∫ o : Obs q, wt K s O.dstar (h n) k o.D * f n o.2 ∂O.law)
      atTop (𝓝 (O.fSide s * kgam K s k 1 * L)) ∧
    ∃ D, ∀ᶠ n in atTop, (∫ o : Obs q, |wt K s O.dstar (h n) k o.D * f n o.2| ∂O.law) ≤ D := by
  let := lawD_prob O
  obtain ⟨B,hB⟩ := wtBound hk s k
  obtain ⟨N,hN⟩ := hb
  let w := fun n => wt K s O.dstar (h n) k
  have hp : ∀ᶠ n in atTop, 0 < h n := hc.eventually self_mem_nhdsWithin
  have hloc := wtLoc hk O s k hc he
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => w n o.D * f n o.2) O.law := by
    filter_upwards [hp,hloc,hN] with n hn hevent hN'
    have hmeas : Measurable (fun o : Obs q => w n o.D * f n o.2) :=
      ((wtMeas hk s _ _ _).comp measurable_fst).mul ((hm n).comp measurable_snd)
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hevent] with d hd
      change Integrable (fun y => w n d * f n y) _
      rcases hd with hw | hmem
      · simp [w,hw]
      · exact (hi n d hmem).const_mul _
    · refine (integrable_const (B / h n * |N|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      filter_upwards [hevent] with d hd
      change ‖∫ y, ‖w n d * f n y‖ ∂O.obs d‖ ≤ _
      have hb' := hB O.dstar _ d hn
      change |w n d| ≤ _ at hb'
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      rcases hd with hw | hmem
      · unfold w; rw [hw, abs_zero, zero_mul]; exact mul_nonneg ((abs_nonneg _).trans hb') (abs_nonneg _)
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul hb' ((hN' _ hmem).trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hb')
  refine ⟨hi', ?_, ?_⟩
  · have hN'' : ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, |O.condE (f n) d| ≤ N := by
      filter_upwards [hN] with n hn d hd
      exact (abs_integral_le_integral_abs).trans (hn d hd)
    refine (wtLimit O hk s k hc he hl (fun n => O.condE (f n))
      (fun n => (hm n).stronglyMeasurable.integral_kernel.measurable) ⟨N,hN''⟩ L ht).congr' ?_
    filter_upwards [hi'] with n hn
    rw [Design.law, Measure.integral_compProd hn]
    simp only [Obs.D, integral_const_mul, Design.condE, w]
  · have hlim := wtLimit O hk s k hc he hl (fun _ _ => sg s k * N) (fun _ => measurable_const)
      ⟨|sg s k * N|,Eventually.of_forall fun _ _ _ => le_rfl⟩ (sg s k * N) (fun _ _ => tendsto_const_nhds)
    let U := O.fSide s * kgam K s k 1 * (sg s k * N)
    refine ⟨U + 1, ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (show U < U+1 by linarith)),hi',hN,hloc,hp]
      with n hn hI hn' hevent hpos
    rw [Design.law,Measure.integral_compProd hI.abs]
    refine le_trans ?_ (le_of_lt hn)
    have hI' := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
    have hiw : Integrable (w n) O.lawD := (integrable_const (B/h n)).mono'
      (wtMeas hk s _ _ _).aestronglyMeasurable (Eventually.of_forall fun d => by
        rw [Real.norm_eq_abs]; exact hB _ _ _ hpos)
    simp only [Real.norm_eq_abs] at hI'
    refine integral_mono_ae hI' (hiw.mul_const _) ?_
    filter_upwards [hevent] with d hd
    change (∫ y, |w n d * f n y| ∂O.obs d) ≤ w n d * (sg s k * N)
    simp only [abs_mul,integral_const_mul]
    rcases hd with hw | hmem
    · simp [w,hw]
    · refine (mul_le_mul_of_nonneg_left (hn' d hmem) (abs_nonneg (w n d))).trans_eq ?_
      rw [show |w n d| = _ from wtAbs hk s k O.dstar d hpos]; unfold w; ring

private theorem iid_concentrate (hX : IsIIDSample P X O) (f : ℕ → Obs q → ℝ)
    (hf : ∀ n, Measurable (f n)) (B : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ o, |f n o| ≤ B n)
    (D : ℝ) (hD : ∀ᶠ n in atTop, (∫ o, |f n o| ∂O.law) ≤ D)
    (hB : Tendsto (fun n => B n * D / n) atTop (𝓝 0))
    (L : ℝ) (ht : Tendsto (fun n => ∫ o, f n o ∂O.law) atTop (𝓝 L)) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ / 2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal (B n * D / n / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hB.div_const ((δ/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hD,hb, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht) _ hd] with n hd' hbn hn hmean
  rw [Real.dist_eq] at hmean
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let Y := fun i => f n ∘ X i
  have hY : ∀ i, MemLp (Y i) 2 P := fun i => MemLp.of_bound
      ((hf n).comp (hX.2.1 i)).aestronglyMeasurable (B n)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbn _)
  have hsum := memLp_finsetSum' (Finset.range n) (f := Y) (fun i _ => hY i)
  let S := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i
  have hm : (∫ ω, S ω ∂P) = ∫ o, f n o ∂O.law := by
    have hy : ∀ i, (∫ ω, Y i ω ∂P) = ∫ o, f n o ∂O.law := by
      intro i
      rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).aestronglyMeasurable]; rfl
    simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [hy, hn'.ne']
  have hv : variance S P ≤ B n * D / n := by
    have hv' : ∀ i, variance (Y i) P ≤ B n * D := by
      intro i
      apply (variance_le_expectation_sq (hY i).1).trans
      have hi := (hY i).integrable (by norm_num)
      refine (integral_mono (hY i).integrable_sq (hi.abs.const_mul (B n)) ?_).trans ?_
      · intro ω
        change Y i ω ^ 2 ≤ B n * |Y i ω|
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hbn (X i ω)) (abs_nonneg _)
      · rw [integral_const_mul]
        have he : (∫ ω, |Y i ω| ∂P) = ∫ o, |f n o| ∂O.law := by
          rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).abs.aestronglyMeasurable]; rfl
        rw [he]
        exact mul_le_mul_of_nonneg_left hd' ((abs_nonneg _).trans (hbn 0))
    have hi : Set.Pairwise (↑(Finset.range n) : Set ℕ) (fun i j => IndepFun (Y i) (Y j) P) := by
      intro i _ j _ hij
      exact (hX.2.2.2.indepFun hij).comp (hf n) (hf n)
    rw [show S = _ from rfl, variance_smul, IndepFun.variance_sum (fun i _ => hY i) hi]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => hv' i)) (sq_nonneg _)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq (X := S)
    (hsum.const_smul (n:ℝ)⁻¹) hd).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  intro ω hω
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  change δ/2 ≤ |S ω - ∫ a, S a ∂P|
  rw [hm]
  have ht' := abs_sub_le (S ω) (∫ o, f n o ∂O.law) L
  simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Y, Function.comp_apply] at ht' ⊢
  linarith

private theorem perturb (hX : IsIIDSample P X O) (f g : ℕ → Obs q → ℝ) (L : ℝ)
    (hc : ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)) L)
    (hi : ∀ᶠ n in atTop, Integrable (fun o => |f n o - g n o|) O.law)
    (ht : Tendsto (fun n => ∫ o, |f n o - g n o| ∂O.law) atTop (𝓝 0)) :
    ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ/2 := by positivity
  let T := fun n o => |f n o - g n o|
  let U := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, T n (X i ω)
  let V := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)
  have ht' : Tendsto (fun n => P {ω | δ/2 ≤ U n ω}) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal (ht.div_const (δ/2))
    rw [zero_div, ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hi, eventually_gt_atTop 0] with n hn hn'
    have hne : (n:ℝ) ≠ 0 := by positivity
    have hm (i : ℕ) : Integrable (T n) (P.map (X i)) := by rw [hX.2.2.1 i]; exact hn
    have hi' (i : ℕ) : Integrable (fun ω => T n (X i ω)) P := (hm i).comp_measurable (hX.2.1 _)
    have hU : Integrable (U n) P := (integrable_finsetSum _ (fun i _ => hi' i)).const_mul _
    have heq : (∫ ω, U n ω ∂P) = ∫ o, T n o ∂O.law := by
      have hm' (i : ℕ) : (∫ ω, T n (X i ω) ∂P) = ∫ o, T n o ∂O.law := by
        rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hm i).aestronglyMeasurable]
      unfold U
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi' i)]; simp [hm',hne]
    have hnn : 0 ≤ᵐ[P] U n := Eventually.of_forall fun ω => by
      change 0 ≤ U n ω; unfold U T; positivity
    have hmark := mul_meas_ge_le_integral_of_nonneg hnn hU (δ/2)
    rw [heq, mul_comm] at hmark
    exact (ofReal_measureReal (μ := P) (s := {ω | δ/2 ≤ U n ω})).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hd).mpr hmark))
  have hlim := ht'.add (hc _ hd)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change δ/2 ≤ U n ω ∨ δ/2 ≤ |V n ω - L|
  have hle : |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - V n ω| ≤ U n ω := by
    unfold U V T
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  have := abs_sub_le ((n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω))) (V n ω) L
  by_contra! h; linarith

set_option maxHeartbeats 800000 in
private theorem weighted (hX : IsIIDSample P X O) (hk : Assumption8 K) {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n:ℝ)*h n) atTop atTop) (s : Side)
    (he : 0 < ε) (hl : O.MeanLimits) (k : ℕ)
    (f : Mark q → ℝ) (hm : Measurable f)
    (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable f (O.obs d))
    (hui : O.UIOn f (Dnbhd O.dstar ε))
    (hlim : HasSideLim s (fun t => O.condE f (O.dstar+t))) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wt K s O.dstar (h n) k (X i ω).D * f (X i ω).2)
      (O.fSide s * kgam K s k 1 * sideLim s (fun t => O.condE f (O.dstar+t))) := by
  let H := fun n : ℕ => Real.sqrt (n*h n)
  let E := fun n => {y | H n < |f y|}
  let g := fun n => (E n)ᶜ.indicator f
  let t := fun n => (E n).indicator (fun y => |f y|)
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const hm.abs
  have hgm (n) : Measurable (g n) := hm.indicator (hE n).compl
  have htm (n) : Measurable (t n) := hm.abs.indicator (hE n)
  have hgi (n) (d) (hd : d ∈ Dnbhd O.dstar ε) : Integrable (g n) (O.obs d) :=
    (hi d hd).indicator (hE n).compl
  have hti (n) (d) (hd : d ∈ Dnbhd O.dstar ε) : Integrable (t n) (O.obs d) :=
    (hi d hd).abs.indicator (hE n)
  have htpos (n y) : 0 ≤ t n y := by unfold t; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have herr (n y) : |f y - g n y| = t n y := by
    by_cases hy : y ∈ E n <;> simp [g,t,hy]
  have hH : Tendsto H atTop atTop := Real.tendsto_sqrt_atTop.comp hnh
  have ht0 : ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (t n) d < η := by
    intro η hη
    obtain ⟨M,hM⟩ := hui η hη
    filter_upwards [hH.eventually (eventually_ge_atTop M)] with n hn d hd
    unfold Design.condE t
    rw [integral_indicator (hE n)]
    refine lt_of_le_of_lt ?_ (hM d hd)
    exact setIntegral_mono_set (hi d hd).abs.integrableOn
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall fun y hy => hn.trans_lt hy)
  have htu (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => h n * u) atTop (sideFilter s) := by
    have hh := hc
    rw [sideBase]
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn using (sideScale s hn).mpr hu
  have hev (u : ℝ) (hu : u ∈ halfLine s) : ∀ᶠ n in atTop, O.dstar + h n * u ∈ Dnbhd O.dstar ε := by
    filter_upwards [(htu u hu).eventually (nearSide he)] with n hn
    exact inD hn _
  have htl (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => O.condE (t n) (O.dstar + h n*u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 η hη] with n hd hn
    rw [Real.dist_eq, sub_zero, Design.condE, abs_of_nonneg (integral_nonneg (f := t n) (htpos n))]
    exact hn _ hd
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨1, ?_⟩
    filter_upwards [ht0 1 one_pos] with n hn d hd
    simp only [abs_of_nonneg (htpos n _)]
    exact (hn d hd).le
  have hgb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |g n y|) d ≤ N := by
    obtain ⟨M,hM⟩ := hui 1 one_pos
    let S := {y | M < |f y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    refine ⟨|M|+1, Eventually.of_forall fun n d hd => ?_⟩
    have hi' := (hi d hd).abs.indicator hS
    refine (integral_mono (hgi n d hd).abs ((integrable_const |M|).add hi') ?_).trans ?_
    · intro y
      change |g n y| ≤ |M| + S.indicator (fun z => |f z|) y
      have hle : |g n y| ≤ |f y| := by by_cases hy : y ∈ E n <;> simp [g,hy]
      refine hle.trans ?_
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi', integral_indicator hS]
      simpa using add_le_add_right (hM d hd).le |M|
  let L := sideLim s (fun t => O.condE f (O.dstar + t))
  have hgl (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => O.condE (g n) (O.dstar + h n*u)) atTop (𝓝 L) := by
    have hfl' := (oneSide hlim).comp (htu u hu)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 (η/2) (half_pos hη), Metric.tendsto_nhds.mp hfl' _ (half_pos hη)] with n hd hn hl'
    let d := O.dstar + h n * u
    have hdist : dist (O.condE f d) (O.condE (g n) d) < η/2 := by
      rw [Real.dist_eq, Design.condE, Design.condE, ← integral_sub (hi d hd) (hgi n d hd)]
      apply lt_of_le_of_lt abs_integral_le_integral_abs
      simp only [herr]; exact hn _ hd
    rw [dist_comm] at hdist
    exact lt_of_le_of_lt (dist_triangle _ (O.condE f d) _) (by simpa using add_lt_add hdist hl')
  let w := fun n => wt K s O.dstar (h n) k
  have hp : ∀ᶠ n in atTop, 0 < h n := hc.eventually self_mem_nhdsWithin
  have hwe : ∀ᶠ n in atTop, (fun o : Obs q => |w n o.D * f o.2 - w n o.D * g n o.2|) =
      (fun o : Obs q => sg s k * (w n o.D * t n o.2)) := by
    filter_upwards [hp] with n hn
    funext o
    rw [← mul_sub, abs_mul, herr, ← mul_assoc, show |w n o.D| = _ from wtAbs hk s k _ _ hn]
  obtain ⟨hit,htt,_⟩ := mean_weighted hk hc he hl s k t htm hti htb 0 htl
  rw [mul_zero] at htt
  obtain ⟨_,hgt,D,hD⟩ := mean_weighted hk hc he hl s k g hgm hgi hgb L hgl
  refine perturb hX (fun n o => w n o.D * f o.2) (fun n o => w n o.D * g n o.2)
    (O.fSide s * kgam K s k 1 * L) ?_ ?_ ?_
  · obtain ⟨B,hB⟩ := wtBound hk s k
    refine iid_concentrate hX (fun n o => w n o.D * g n o.2) (fun n => ((wtMeas hk s _ _ _).comp measurable_fst).mul
      ((hgm n).comp measurable_snd)) (fun n => B / h n * H n) ?_ D hD ?_ _ hgt
    · filter_upwards [hp] with n hn o
      have hle : |g n o.2| ≤ H n := by
        by_cases hy : o.2 ∈ E n
        · simpa [g,hy,H] using (Real.sqrt_nonneg ((n:ℝ)*h n))
        · simpa [g,hy] using (le_of_not_gt hy : |f o.2| ≤ H n)
      rw [abs_mul]
      exact mul_le_mul (hB _ _ _ hn) hle (abs_nonneg _) ((abs_nonneg _).trans (hB O.dstar _ o.D hn))
    · have lim := hH.inv_tendsto_atTop.const_mul (B*D)
      rw [mul_zero] at lim
      refine lim.congr' ?_
      filter_upwards [hp,eventually_gt_atTop 0] with n hn hn'
      have hnp : 0 < (n:ℝ) := by exact_mod_cast hn'
      simp only [Pi.inv_apply,H]
      have hx : 0 < (n:ℝ) * h n := mul_pos hnp hn
      rw [show B / h n * Real.sqrt (n * h n) * D / n = B * D * Real.sqrt (n*h n) / (n*h n) by ring]
      field_simp
      rw [Real.sq_sqrt hx.le, mul_assoc (B * D)]
  · filter_upwards [hwe,hit] with n hn hi'
    rw [hn]; exact hi'.const_mul _
  · have lim := htt.const_mul (sg s k)
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hwe] with n hn
    rw [hn,integral_const_mul]

private def probable (P : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t h hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => measure_mono fun _ he h' => he (hs h'))
  inter_sets := by
    intro s t h g
    change Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0) at h
    change Tendsto (fun n => P {ω | (n,ω) ∉ t}) atTop (𝓝 0) at g
    have hu := h.add g
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
    intro ω hw
    change (n,ω) ∉ s ∨ (n,ω) ∉ t
    exact not_and_or.mp hw

private theorem highN : Tendsto Prod.fst (probable P) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  change Tendsto (fun n => P {ω | ¬ k ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn using by simp [hn]

private theorem cp {f : ℕ → Ω → ℝ} {a : ℝ} : ConvInProb P f a ↔
    Tendsto (fun z : ℕ × Ω => f z.1 z.2) (probable P) (𝓝 a) := by
  rw [ConvInProb, Metric.tendsto_nhds]
  refine forall_congr' fun δ => forall_congr' fun _ => ?_
  change _ ↔ Tendsto (fun n => P {ω | ¬ dist (f n ω) a < δ}) atTop (𝓝 0)
  simp only [not_lt, Real.dist_eq]

private theorem noCut (hX : IsIIDSample P X O) :
    ∀ᶠ z in probable P, ∀ i, (X i z.2).D ≠ O.dstar := by
  have ha : ∀ᵐ ω ∂P, ∀ i, (X i ω).D ≠ O.dstar := by
    refine ae_all_iff.mpr fun i => ?_
    have he : ∀ᵐ o ∂P.map (X i), o.1 ≠ O.dstar := by
      rw [hX.2.2.1, Design.law]
      apply Measure.ae_compProd_of_ae_fst _ (measurableSet_singleton _).compl
      unfold Design.lawD
      exact Measure.ae_ne _ _
    exact ae_of_ae_map (hX.2.1 i).aemeasurable he
  change Tendsto (fun _ : ℕ => P {ω | ¬ ∀ i, (X i ω).D ≠ O.dstar}) atTop (𝓝 0)
  rw [ae_iff] at ha
  simp only [ha]; exact tendsto_const_nhds

private theorem matLim {ι : Type*} {A : Matrix ι ι ℝ} {G : ℕ → Ω → Matrix ι ι ℝ}
    (hG : ConvInProbMat P G A) : Tendsto (fun z => G z.1 z.2) (probable P) (𝓝 A) :=
  by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := cp.mp (hG i j)
    exact h

private theorem invLim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {G : ℕ × Ω → Matrix ι ι ℝ} {v : ι → ℝ} {V : ℕ × Ω → ι → ℝ}
    (hG : Tendsto G (probable P) (𝓝 A)) (hA : IsUnit A.det) (hV : Tendsto V (probable P) (𝓝 v)) :
    Tendsto (fun z => (G z)⁻¹ *ᵥ V z) (probable P) (𝓝 (A⁻¹ *ᵥ v)) := by
  have hi := (continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)).tendsto.comp hG
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hi.prodMk_nhds hV)

private def rhs (O : Design q) (K : ℝ → ℝ) (s : Side) (a : ℝ) (b : Vec q) : Fin 2 ⊕ Fin q → ℝ :=
  Sum.elim (fun i => O.fSide s * kgam K s i.val 1 * a)
    (fun j => O.fSide s * kgam K s 0 1 * b j)

private theorem covProd (O : Design q) (s : Side) (hl : O.MeanLimits) (j : Fin q) (v : Vec q) :
    (O.covZW s *ᵥ v) j = (O.muZW0 s *ᵥ v) j - O.muZ0 s j * (O.muW0 s ⬝ᵥ v) := by
  have h (k : Fin q) : O.covZW s j k = O.muZW0 s j k - O.muZ0 s j * O.muW0 s k := by
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have hlim := (oneSide ((hl s).2.2.2.2.1 j k)).sub ((oneSide ((hl s).2.2.2.1 j)).mul (oneSide ((hl s).2.2.1 k)))
    exact hlim.limUnder_eq
  simp only [mulVec,dotProduct,h,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

private theorem psiActs (O : Design q) (K : ℝ → ℝ) (s : Side) (hl : O.MeanLimits)
    (a : ℝ) (v : Vec q) :
    O.Psi1 K s *ᵥ Sum.elim ![a - O.muW0 s ⬝ᵥ v,0] v =
      rhs O K s a (fun j => O.muZ0 s j * a + (O.covZW s *ᵥ v) j) := by
  ext i
  rcases i with i | i
  · simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Design.Psi1,Matrix.smul_apply,
      smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.of_apply,vecMulVec_apply,
      Sum.elim_inl,Sum.elim_inr,Fin.val_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_zero,rhs,← Finset.mul_sum, mul_assoc]
    ring
  · rw [rhs,Sum.elim_inr,covProd O s hl]
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Design.Psi1,Matrix.smul_apply,
      smul_eq_mul,fromBlocks_apply₂₁,fromBlocks_apply₂₂,vecMulVec_apply,
      Sum.elim_inl,Sum.elim_inr,Fin.val_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_zero,Finset.mul_sum,mul_assoc]
    simp only [← Finset.mul_sum]
    ring

private def γpop (O : Design q) (s : Side) := (O.covZW s)⁻¹ *ᵥ O.covZY s
private def αpop (O : Design q) (s : Side) := sideLim s O.muY - O.muW0 s ⬝ᵥ γpop O s

private theorem population (O : Design q) (K : ℝ → ℝ) (s : Side) (hl : O.MeanLimits)
    (hinv : IsUnit (O.Psi1 K s).det) :
    (O.Psi1 K s)⁻¹ *ᵥ rhs O K s (sideLim s O.muY) (fun j => sideLim s (O.muZY j)) =
      Sum.elim ![αpop O s,0] (γpop O s) ∧
    ∀ j, sideLim s (O.muZY j) - αpop O s * O.muZ0 s j - (O.muZW0 s *ᵥ γpop O s) j = 0 := by
  have hu : IsUnit (O.covZW s).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hzero := psiActs O K s hl 0 v
    rw [hv'] at hzero
    have hR : rhs O K s 0 (fun j => O.muZ0 s j * 0 + (0 : Vec q) j) = 0 := by
      ext i; cases i <;> simp [rhs]
    rw [hR] at hzero
    have h' := Matrix.eq_zero_of_mulVec_eq_zero hinv.ne_zero hzero
    apply hv
    funext j
    exact congrFun h' (Sum.inr j)
  have hprod : O.covZW s *ᵥ γpop O s = O.covZY s := by
    rw [γpop,mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]
  have hzy (j : Fin q) : O.covZY s j = sideLim s (O.muZY j) - O.muZ0 s j * sideLim s O.muY := by
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    exact ((oneSide ((hl s).2.2.2.2.2 j)).sub
      ((oneSide ((hl s).2.2.2.1 j)).mul (oneSide ((hl s).2.1)))).limUnder_eq
  constructor
  · have h := psiActs O K s hl (sideLim s O.muY) (γpop O s)
    simp only [hprod,hzy,add_sub_cancel] at h
    rw [← h,mulVec_mulVec,nonsing_inv_mul _ hinv,one_mulVec]; rfl
  · intro j
    have h := congrFun hprod j
    rw [covProd O s hl,hzy] at h
    unfold αpop; linarith

private theorem proj (O : Design q) (he : 0 < ε) (hi : O.MeansIntegrable ε) (hl : O.MeanLimits)
    (hp : ∀ j, sideLim Side.minus (O.muZY j) - αpop O Side.minus * O.muZ0 Side.minus j -
      (O.muZW0 Side.minus *ᵥ γpop O Side.minus) j = 0) :
    ∃ c : ℝ,
      (∀ j, Tendsto (fun t => O.condE (fun y => (y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) * y.2.2.1 j)
        (O.dstar + t)) (𝓝[<] 0) (𝓝 0)) ∧
      Tendsto (fun t => O.condE (fun y => y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) (O.dstar + t))
        (𝓝[<] 0) (𝓝 0) := by
  let s := Side.minus
  let a := αpop O s
  let v := γpop O s
  refine ⟨a, ?_, ?_⟩
  · intro j
    have h : Tendsto (fun t => O.muZY j t - a * O.muZ j t - ∑ k, O.muZW j k t * v k)
        (sideFilter s) (𝓝 (sideLim s (O.muZY j) - a * O.muZ0 s j - (O.muZW0 s *ᵥ v) j)) :=
      ((oneSide ((hl s).2.2.2.2.2 j)).sub ((oneSide ((hl s).2.2.2.1 j)).const_mul a)).sub
        (tendsto_finsetSum _ fun k _ => (oneSide ((hl s).2.2.2.2.1 j k)).mul_const (v k))
    rw [show sideLim s (O.muZY j) - a * O.muZ0 s j - (O.muZW0 s *ᵥ v) j = 0 from hp j] at h
    refine h.congr' ?_
    filter_upwards [nearSide (s := s) he] with t ht
    have hd := hi _ (inD ht O.dstar)
    let d := O.dstar + t
    have hw (k) : Integrable (fun y : Mark q => y.2.2.1 j * y.2.1 k * v k) (O.obs d) :=
      (hd.2.2.2.1 j k).mul_const _
    have hz := (hd.2.2.1 j).const_mul a
    have hy := hd.2.2.2.2 j
    have hiw := integrable_finsetSum Finset.univ fun k _ => hw k
    have heq (y : Mark q) : (y.1 - a - y.2.1 ⬝ᵥ O.gammaMinusLim) * y.2.2.1 j =
        y.2.2.1 j * y.1 - a*y.2.2.1 j - ∑ k, y.2.2.1 j * y.2.1 k * v k := by
      simp only [dotProduct, mul_assoc,← Finset.mul_sum]
      change (_ - _ - _)*_ = _ - _ - _ * (∑ k, y.2.1 k * O.gammaMinusLim k)
      ring
    simp only [Design.condE,heq]
    rw [integral_sub (hy.sub' hz) hiw,integral_sub hy hz,integral_const_mul,
      integral_finsetSum _ (fun k _ => hw k)]
    simp only [integral_mul_const]; rfl
  · have h : Tendsto (fun t => O.muY t - a - ∑ k, O.muW k t * v k)
        (sideFilter s) (𝓝 (sideLim s O.muY - a - O.muW0 s ⬝ᵥ v)) :=
      ((oneSide ((hl s).2.1)).sub_const a).sub
        (tendsto_finsetSum _ fun k _ => (oneSide ((hl s).2.2.1 k)).mul_const (v k))
    rw [show sideLim s O.muY - a - O.muW0 s ⬝ᵥ v = 0 by unfold a αpop v; ring] at h
    refine h.congr' ?_
    filter_upwards [nearSide (s := s) he] with t ht
    have hd := hi _ (inD ht O.dstar)
    have hw (k) := (hd.2.1 k).mul_const (v k)
    have hiw := integrable_finsetSum Finset.univ fun k _ => hw k
    change _ = ∫ y, y.1 - a - ∑ k, y.2.1 k * v k ∂O.obs (O.dstar+t)
    rw [integral_sub (hd.1.sub' (integrable_const a)) hiw,integral_sub hd.1 (integrable_const a),
      integral_finsetSum _ (fun k _ => hw k)]
    simp only [integral_mul_const,integral_const,probReal_univ,one_smul]; rfl

set_option maxHeartbeats 1400000 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (hlim : O.MeanLimits)
    (hinv : ∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det) :
    ConvInProb P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).tauHatPdd (path X ω) n)
      (O.tauYRdd - O.tauWRdd ⬝ᵥ O.gammaMinusLim) ∧
    ∃ c : ℝ,
      (∀ j, Tendsto (fun t => O.condE (fun y => (y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) * y.2.2.1 j)
        (O.dstar + t)) (𝓝[<] 0) (𝓝 0)) ∧
      Tendsto (fun t => O.condE (fun y => y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) (O.dstar + t))
        (𝓝[<] 0) (𝓝 0) := by
  let T := fun n => (⟨K,O.dstar,hn n,hn n⟩ : Tuning)
  have hh : Tendsto hn atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh0,Eventually.of_forall hpos⟩
  have scalar (s : Side) (k : ℕ) : ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wt K s O.dstar (hn n) k (X i ω).D) (O.fSide s * kgam K s k 1) := by
    have hconst : (fun t => O.condE (fun _ => 1) (O.dstar+t)) = fun _ => 1 := by
      ext; simp [Design.condE]
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have ht := weighted hX h8 hh hnh s hε hlim k (fun _ => 1) measurable_const
      (fun _ _ => integrable_const _) (by intro η hη; refine ⟨1,fun d _ => ?_⟩; simpa)
      (by rw [hconst]; exact ⟨1,tendsto_const_nhds⟩)
    have heq : limUnder (sideFilter s) (fun _ => (1:ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
    simpa only [hconst,sideLim,heq,mul_one] using ht
  have hpsi (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).PsiHat1 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi1 K s)) := by
    refine matLim (G := fun n ω => (T n).PsiHat1 s (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar s (i.val+j.val)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
  have hnu (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).nuHat s (path X z.2) z.1)
      (probable P) (𝓝 (Sum.elim ![αpop O s,0] (γpop O s))) := by
    rw [← (population O K s hlim (hinv s).2).1]
    unfold Tuning.nuHat
    refine invLim (hpsi s) (hinv s).2 ?_
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i with
    | inl a =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim a.val (fun y => y.1) measurable_fst
        (fun d hd => (hmi d hd).1) hui.1 ((hlim s).2.1))
      simpa only [Tuning.avg,Tuning.wt,T,r,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,rhs,Sum.elim_inl,Obs.Y,path,mul_assoc,mul_comm,mul_left_comm] using! ht
    | inr j =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim 0 (fun y => y.2.2.1 j * y.1) (by fun_prop)
        (fun d hd => (hmi d hd).2.2.2.2 j) (hui.2.2.2.2 j) ((hlim s).2.2.2.2.2 j))
      change Tendsto _ _ (𝓝 (O.fSide s * kgam K s 0 1 * sideLim s (O.muZY j))) at ht
      simpa only [Tuning.avg,Tuning.wt,T,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,one_mul,rhs,Sum.elim_inr,Obs.Y,Obs.Z,path,pow_zero,mul_one,mul_assoc,mul_comm,mul_left_comm] using! ht
  have hG : Tendsto (fun z : ℕ × Ω => (T z.1).GammaHat1 Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Gamma1 K Side.plus)) := by
    refine matLim (G := fun n ω => (T n).GammaHat1 Side.plus (path X ω) n) ?_
    intro i b
    have ht := scalar Side.plus (i.val+b.val)
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
      fin_cases a <;> simp [Tuning.R1]
    simpa only [Tuning.GammaHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, r, Design.Gamma1, Matrix.of_apply, Tuning.wt,
      T, path, wt, mul_assoc, pow_add] using! ht
  have hw (j : Fin q) : Tendsto (fun z : ℕ × Ω => (T z.1).betaHatW0 Side.plus (path X z.2) z.1 j)
      (probable P) (𝓝 (O.muW0 Side.plus j)) := by
    let b : Fin 2 → ℝ := ![O.muW0 Side.plus j,0]
    have hb : Tendsto (fun z : ℕ × Ω => (T z.1).llCoef Side.plus (path X z.2) z.1 (fun o => o.W j))
        (probable P) (𝓝 b) := by
      have he : (O.Gamma1 K Side.plus)⁻¹ *ᵥ (O.Gamma1 K Side.plus *ᵥ b) = b := by
        rw [mulVec_mulVec,nonsing_inv_mul _ (hinv _).1,one_mulVec]
      conv_rhs => rw [← he]
      unfold Tuning.llCoef
      refine invLim hG (hinv _).1 ?_
      refine tendsto_pi_nhds.mpr fun i => ?_
      have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
        fin_cases a <;> simp [Tuning.R1]
      have ht := cp.mp (weighted hX h8 hh hnh Side.plus hε hlim i.val (fun y => y.2.1 j) (by fun_prop)
        (fun d hd => (hmi d hd).2.1 j) (hui.2.1 j) ((hlim _).2.2.1 j))
      have heq : (O.Gamma1 K Side.plus *ᵥ b) i = O.fSide Side.plus * kgam K Side.plus i.val 1 * O.muW0 Side.plus j := by
        simp [b,Design.Gamma1,mulVec,dotProduct,Fin.sum_univ_two]
      rw [heq]
      simpa only [Tuning.avg,Tuning.wt,T,r,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,Obs.W,path,mul_assoc,mul_comm,mul_left_comm] using! ht
    exact tendsto_pi_nhds.mp hb 0
  have hfit (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).alphaHat0 s (path X z.2) z.1 +
      (T z.1).betaHatW0 Side.plus (path X z.2) z.1 ⬝ᵥ (T z.1).gammaHat s (path X z.2) z.1)
      (probable P) (𝓝 (αpop O s + O.muW0 Side.plus ⬝ᵥ γpop O s)) := by
    have h := tendsto_pi_nhds.mp (hnu s)
    exact (h (Sum.inl 0)).add (tendsto_finsetSum _ fun j _ => (hw j).mul (h (Sum.inr j)))
  constructor
  · apply cp.mpr
    have h := (hfit Side.plus).sub (hfit Side.minus)
    unfold αpop at h
    rw [sub_add_cancel,sub_add_eq_add_sub] at h
    unfold Design.tauYRdd Design.tauWRdd
    rw [sub_dotProduct]
    convert h using 2
    · rfl
    · unfold γpop Design.gammaMinusLim; ring
  · exact proj O hε hmi hlim (population O K Side.minus hlim (hinv _).2).2
