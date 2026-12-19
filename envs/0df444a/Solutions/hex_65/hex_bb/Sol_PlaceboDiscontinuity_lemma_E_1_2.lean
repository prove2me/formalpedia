-- Prove2me | solution 2 for PlaceboDiscontinuity.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:06.643543+00:00
-- url     : https://prove2.me/submissions/78701891-296c-46aa-89c3-7f9d0b04eb51

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

-- Signed kernel law of large numbers adapted from the account proof of Proposition 2.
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
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) (hl : HasSideLim s (fun t => O.fD (O.dstar+t)))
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
  have hfd := oneSide hl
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
    (s : Side) (hl : HasSideLim s (fun t => O.fD (O.dstar+t))) (k : ℕ) (f : ℕ → Mark q → ℝ)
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
    (he : 0 < ε) (hl : HasSideLim s (fun t => O.fD (O.dstar+t))) (k : ℕ)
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
  obtain ⟨hit,htt,_⟩ := mean_weighted hk hc he s hl k t htm hti htb 0 htl
  rw [mul_zero] at htt
  obtain ⟨_,hgt,D,hD⟩ := mean_weighted hk hc he s hl k g hgm hgi hgb L hgl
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

private theorem boxReflect (hk : Assumption8 K) : kgam K Side.minus 0 1 = ∫ u in Ioi (0:ℝ), K u := by
  simp only [kgam,halfLine,pow_zero,pow_one,one_mul]
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [Set.indicator,hk.2.1]

private theorem powerInt (hk : Assumption8 K) (k : ℕ) :
    IntegrableOn (fun x => x^k * K x) (halfLine Side.minus) := by
  obtain ⟨hm,R,C,hr,hb⟩ := kernelShape hk one_pos (⟨false,k,none,none⟩ : Coord 0)
  change Measurable (fun x => K x * x^k) at hm
  change ∀ u, R < |u| → K u * u^k = 0 at hr
  change ∀ u, |K u * u^k| ≤ C at hb
  have hB : Integrable ((Icc (-R) R).indicator (fun _ => C)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
  suffices h : Integrable (fun x => K x * x^k) volume by
    simpa only [mul_comm] using h.integrableOn (s := halfLine Side.minus)
  refine hB.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : |x| ≤ R
  · rw [indicator_of_mem (show x ∈ Icc (-R) R from abs_le.mp hx)]; exact hb x
  · rw [hr _ (lt_of_not_ge hx),abs_zero,indicator_of_notMem (show x ∉ Icc (-R) R from fun h => hx (abs_le.mpr h))]

private theorem gramUnit (hk : Assumption8 K)
    (hne : O.fSide Side.minus * kgam K Side.minus 0 1 ≠ 0) :
    IsUnit (O.Gamma1 K Side.minus).det := by
  let m := fun k => kgam K Side.minus k 1
  have h0 : m 0 ≠ 0 := right_ne_zero_of_mul hne
  have hf := left_ne_zero_of_mul hne
  rw [isUnit_iff_ne_zero,det_fin_two]
  change O.fSide Side.minus * m 0 * (O.fSide Side.minus * m 2) -
    O.fSide Side.minus * m 1 * (O.fSide Side.minus * m 1) ≠ 0
  intro hz
  have hdet : m 0 * m 2 - m 1 ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show (O.fSide Side.minus)^2 * (m 0 * m 2 - m 1 ^ 2) = 0 by
      linear_combination hz)).resolve_left (pow_ne_zero _ hf)
  let μ := (volume : Measure ℝ).restrict (halfLine Side.minus)
  let F := fun x : ℝ => (m 0*x - m 1)^2 * K x
  have heq : F = fun x => (m 0)^2 * (x^2 * K x) - (2*m 0*m 1) * (x^1 * K x) +
      (m 1)^2 * (x^0 * K x) := by funext x; unfold F; ring
  have ht (k) : Integrable (fun x => x^k * K x) μ := powerInt hk k
  have ht2 := (ht 2).const_mul ((m 0)^2)
  have ht1 := (ht 1).const_mul (2*m 0*m 1)
  have ht0 := (ht 0).const_mul ((m 1)^2)
  have hi : Integrable F μ := by rw [heq]; exact (ht2.sub ht1).add ht0
  have hnn : 0 ≤ F := fun x => mul_nonneg (sq_nonneg _) (hk.1 _)
  have hzero : (∫ x, F x ∂μ) = 0 := by
    have hm (k : ℕ) : (∫ x, x^k * K x ∂μ) = m k := by simp [m,kgam,μ]
    rw [heq,integral_add (ht2.sub' ht1) ht0,integral_sub ht2 ht1]
    simp only [integral_const_mul,hm]
    linear_combination m 0 * hdet
  have ha := (integral_eq_zero_iff_of_nonneg hnn hi).mp hzero
  apply h0
  simp only [m,kgam,pow_zero,pow_one,one_mul]
  have he : K =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [ha,μ.ae_ne (m 1 / m 0)] with x hx hne'
    have hn : m 0 * x - m 1 ≠ 0 := by
      intro h; apply hne'; rw [eq_div_iff h0,mul_comm]; exact sub_eq_zero.mp h
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hn)
  exact (integral_congr_ae he).trans (integral_zero _ _)

-- The normalized Gram inverse is only continuous if the limiting kernel mass is nonzero.
-- At zero mass we instead bound the total absolute weight of the fitted term.
private def basis (a : ℝ) := ![1,a]
private def sampleGram {n : ℕ} (w t : Fin n → ℝ) := ∑ i, w i • vecMulVec (basis (t i)) (basis (t i))
private def leverage {n : ℕ} (w t : Fin n → ℝ) (i j : Fin n) :=
  w i * w j * (basis (t i) ⬝ᵥ ((sampleGram w t)⁻¹ *ᵥ basis (t j)))

private theorem leverageBound {n : ℕ} (w t : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, |leverage w t i j|) ≤ 2 * ∑ i, w i := by
  let A := ∑ i, w i
  let B := ∑ i, w i * t i
  let C := ∑ i, w i * t i^2
  let D := A*C-B^2
  let H := fun a b => C - B*a - B*b + A*a*b
  have entry (a b : Fin 2) : sampleGram w t a b = ∑ i, w i * (basis (t i) a * basis (t i) b) := by
    simp only [sampleGram,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  have h00 : sampleGram w t 0 0 = A := by simp [entry,basis,A]
  have h01 : sampleGram w t 0 1 = B := by simp [entry,basis,B]
  have h10 : sampleGram w t 1 0 = B := by simp [entry,basis,B]
  have h11 : sampleGram w t 1 1 = C := by simp [entry,basis,C,sq]
  have e (a b : ℝ) : H a b = ∑ k, w k * ((t k-a)*(t k-b)) := by
    simp only [H,A,B,C,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have nonneg (a : ℝ) : 0 ≤ H a a := by
    rw [e]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hw _) (mul_self_nonneg _)
  have hcross (a b : ℝ) : |H a b| ≤ (H a a + H b b)/2 := by
    rw [e,e,e,← Finset.sum_add_distrib,Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul,abs_of_nonneg (hw k),← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw _)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((t k-a)+(t k-b))], by nlinarith [sq_nonneg ((t k-a)-(t k-b))]⟩
  have htotal : ∑ i, w i * H (t i) (t i) = 2 * D := by
    have he (i) : w i * H (t i) (t i) = C * w i - 2*B * (w i*t i) + A * (w i*t i^2) := by unfold H; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    change C * A - 2*B * B + A * C = 2 * D
    unfold D; ring
  have hD : 0 ≤ D := by
    have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (nonneg (t i))
    rw [htotal] at h; linarith
  have hcoef (i j) : leverage w t i j = w i * w j * (D⁻¹ * H (t i) (t j)) := by
    simp only [leverage,inv_def,Ring.inverse_eq_inv',adjugate_fin_two,det_fin_two,h00,h01,h10,h11,
      basis,mulVec,dotProduct,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,H,D,sq]
    ring
  by_cases hz : D = 0
  · simp only [hcoef,hz,_root_.inv_zero,zero_mul,mul_zero,abs_zero,Finset.sum_const_zero]
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Finset.sum_nonneg fun i _ => hw i)
  calc
    _ ≤ ∑ i, ∑ j, D⁻¹ / 2 * (w i * H (t i) (t i) * w j + w i * (w j * H (t j) (t j))) := by
      apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
      rw [hcoef,abs_mul,abs_of_nonneg (mul_nonneg (hw i) (hw j)),abs_mul,abs_of_nonneg (inv_nonneg.mpr hD)]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcross _ _) (inv_nonneg.mpr hD))
        (mul_nonneg (hw i) (hw j))) (le_of_eq ?_)
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,htotal]
      field_simp
      <;> ring

section Product
variable {n : ℕ}
private abbrev Sample (q n : ℕ) := Fin n → Obs q
private def sampleLaw (O : Design q) (n : ℕ) := Measure.pi (fun _ : Fin n => O.law)
private def absE (x : ℝ) := ENNReal.ofReal |x|
private theorem absMul (x y : ℝ) : absE (x*y) = absE x * absE y := by
  unfold absE; rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

private theorem markBound (r : Mark q → ℝ) (hr : Measurable r) (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable r (O.obs d))
    (hui : O.UIOn r (Dnbhd O.dstar ε)) : ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ d ∈ Dnbhd O.dstar ε,
      (∫⁻ y, absE (r y) ∂O.obs d) ≤ C := by
  obtain ⟨M,hM⟩ := hui 1 one_pos
  refine ⟨ENNReal.ofReal (|M|+1), ENNReal.ofReal_ne_top, fun d hd => ?_⟩
  rw [show (fun y => absE (r y)) = (fun y => ENNReal.ofReal |r y|) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (hi d hd).abs (Eventually.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let S := {y | M < |r y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hr.abs
  have hi' := (hi d hd).abs.indicator hS
  refine (integral_mono (hi d hd).abs ((integrable_const |M|).add hi') ?_).trans ?_
  · intro y
    change |r y| ≤ |M| + S.indicator (fun z => |r z|) y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi', integral_indicator hS]
    simpa [S] using add_le_add_right (hM d hd).le |M|

-- Integrate out one mark conditional on every running variable and all other observations.
private theorem removeMark (i : Fin n) (G : Sample q n → ENNReal) (hG : Measurable G)
    (hfix : ∀ x d y, G (Function.update x i (d,y)) = G (Function.update x i (d,0)))
    (hoff : ∀ x, (x i).D ∉ Dnbhd O.dstar ε → G x = 0)
    (r : Mark q → ℝ) (hr : Measurable r) {C : ENNReal}
    (hb : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (r y) ∂O.obs d) ≤ C) :
    (∫⁻ x, G x * absE (r (x i).2) ∂sampleLaw O n) ≤ (∫⁻ x, G x ∂sampleLaw O n) * C := by
  let := lawD_prob O
  haveI : IsProbabilityMeasure O.law := by unfold Design.law; infer_instance
  have hm : Measurable (fun x : Sample q n => G x * absE (r (x i).2)) :=
    hG.mul (hr.comp (measurable_pi_apply i).snd).abs.ennreal_ofReal
  rw [← lintegral_mul_const _ hG]
  apply lintegral_le_of_lmarginal_le (μ := fun _ : Fin n => O.law) {i} hm (hG.mul (measurable_const (a := C)))
  rw [lmarginal_singleton,lmarginal_singleton]
  intro x
  change (∫⁻ o, G (Function.update x i o) * absE (r (Function.update x i o i).2) ∂O.law) ≤
    ∫⁻ o, G (Function.update x i o) * C ∂O.law
  have h1 : Measurable (fun o => G (Function.update x i o) * absE (r (Function.update x i o i).2)) :=
    hm.comp (measurable_update x)
  have h2 : Measurable (fun o => G (Function.update x i o) * C) := (hG.comp (measurable_update x)).mul measurable_const
  rw [Design.law,Measure.lintegral_compProd h1,Measure.lintegral_compProd h2]
  apply lintegral_mono; intro d
  simp only [Function.update_self,hfix,lintegral_const,measure_univ,mul_one]
  rw [lintegral_const_mul _ (show Measurable (fun y => absE (r y)) from hr.abs.ennreal_ofReal)]
  by_cases hd : d ∈ Dnbhd O.dstar ε
  · exact mul_le_mul_right (hb d hd) _
  · have hz := hoff (Function.update x i (d,0)) (by simpa [Obs.D] using hd)
    rw [hz,zero_mul,zero_mul]

private theorem removePair (i j : Fin n) (G : Sample q n → ENNReal) (hG : Measurable G)
    (hfix : ∀ x k d y, G (Function.update x k (d,y)) = G (Function.update x k (d,0)))
    (hoff : ∀ x, ((x i).D ∉ Dnbhd O.dstar ε ∨ (x j).D ∉ Dnbhd O.dstar ε) → G x = 0)
    (Z W : Mark q → ℝ) (hZ : Measurable Z) (hW : Measurable W) {A B C : ENNReal}
    (ha : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (Z y) ∂O.obs d) ≤ A)
    (hb : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (W y) ∂O.obs d) ≤ B)
    (hc : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (Z y * W y) ∂O.obs d) ≤ C) :
    (∫⁻ x, G x * (absE (Z (x i).2) * absE (W (x j).2)) ∂sampleLaw O n) ≤
      (∫⁻ x, G x ∂sampleLaw O n) * (C+B*A) := by
  by_cases hij : i = j
  · subst j
    simp only [← absMul]
    exact (removeMark i G hG (fun x => hfix x i) (fun x h => hoff x (Or.inl h))
      (fun y => Z y * W y) (hZ.mul hW) hc).trans (mul_le_mul_right (le_add_right le_rfl) _)
  have h1 := removeMark i (fun x => G x * absE (W (x j).2))
    (hG.mul (hW.comp (measurable_pi_apply j).snd).abs.ennreal_ofReal)
    (fun x d y => by simp only [hfix x i d y,Function.update_of_ne (Ne.symm hij)])
    (fun x h => by rw [hoff x (Or.inl h),zero_mul]) Z hZ ha
  have h2 := removeMark j G hG (fun x => hfix x j) (fun x h => hoff x (Or.inr h)) W hW hb
  simp only [mul_assoc,mul_comm (absE (W _)) (absE (Z _))] at h1
  refine h1.trans ?_
  have h3 := mul_le_mul_left h2 A
  rw [mul_assoc] at h3
  exact h3.trans (mul_le_mul_right (le_add_left le_rfl) _)

private theorem sampleMap (hX : IsIIDSample P X O) (n : ℕ) :
    Measure.map (fun ω (i : Fin n) => X i.val ω) P = sampleLaw O n := by
  have h := hX.2.2.2.precomp (show Function.Injective (fun i : Fin n => i.val) from Fin.val_injective)
  have hd := h.map_fun_eq_pi_map (fun i : Fin n => (hX.2.1 i.val).aemeasurable)
  simpa only [hX.2.2.1,sampleLaw] using hd

private def correction (w t : ℝ → ℝ) (Z W : Mark q → ℝ) (x : Sample q n) :=
  ∑ i, ∑ j, leverage (fun k => w (x k).D) (fun k => t (x k).D) i j * (Z (x i).2 * W (x j).2)

private theorem levMeas (w t : ℝ → ℝ) (hw : Measurable w) (ht : Measurable t) (i j : Fin n) :
    Measurable (fun x : Sample q n => leverage (fun k => w (x k).D) (fun k => t (x k).D) i j) := by
  simp only [leverage,Matrix.inv_def,Ring.inverse_eq_inv',adjugate_fin_two,det_fin_two,
    sampleGram,Matrix.of_apply,Matrix.sum_apply,vecMulVec_apply,basis,mulVec,dotProduct,Fin.sum_univ_two,Matrix.smul_apply,
    smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Obs.D]
  fun_prop

private theorem corrMeas (w t : ℝ → ℝ) (hw : Measurable w) (ht : Measurable t)
    (Z W : Mark q → ℝ) (hZ : Measurable Z) (hW : Measurable W) :
    Measurable (correction (n := n) w t Z W) := by
  unfold correction
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (levMeas w t hw ht i j).mul ((hZ.comp (measurable_pi_apply i).snd).mul (hW.comp (measurable_pi_apply j).snd))

private theorem pairSum {F : Fin n → Fin n → Sample q n → ENNReal} (O : Design q)
    (hF : ∀ i j, Measurable (F i j)) :
    (∫⁻ x, ∑ i, ∑ j, F i j x ∂sampleLaw O n) = ∑ i, ∑ j, ∫⁻ x, F i j x ∂sampleLaw O n := by
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hF i j)]
  exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hF i j

private theorem corrBound (w t : ℝ → ℝ) (hw : Measurable w) (ht : Measurable t)
    (hw0 : ∀ d, 0 ≤ w d) (hlocal : ∀ d ∉ Dnbhd O.dstar ε, w d = 0)
    (Z W : Mark q → ℝ) (hZ : Measurable Z) (hW : Measurable W) {A B C : ENNReal}
    (ha : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (Z y) ∂O.obs d) ≤ A)
    (hb : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (W y) ∂O.obs d) ≤ B)
    (hc : ∀ d ∈ Dnbhd O.dstar ε, (∫⁻ y, absE (Z y * W y) ∂O.obs d) ≤ C) :
    (∫⁻ x, absE (correction w t Z W x) ∂sampleLaw O n) ≤
      (∫⁻ x : Sample q n, ENNReal.ofReal (2 * ∑ i, w (x i).D) ∂sampleLaw O n) * (C+B*A) := by
  let L := fun (i j : Fin n) (x : Sample q n) => leverage (fun k => w (x k).D) (fun k => t (x k).D) i j
  let G := fun i j x => absE (L i j x)
  let F := fun i j x => G i j x * (absE (Z (x i).2) * absE (W (x j).2))
  have hg (i j) : Measurable (G i j) := (levMeas w t hw ht i j).abs.ennreal_ofReal
  have hf (i j) : Measurable (F i j) := (hg i j).mul
    ((hZ.comp (measurable_pi_apply i).snd).abs.ennreal_ofReal.mul (hW.comp (measurable_pi_apply j).snd).abs.ennreal_ofReal)
  have hsum (f : Fin n → ℝ) : absE (∑ i, f i) ≤ ∑ i, absE (f i) := by
    unfold absE; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∫⁻ x, ∑ i, ∑ j, F i j x ∂sampleLaw O n := by
      apply lintegral_mono; intro x
      refine (hsum _).trans (Finset.sum_le_sum fun i _ => (hsum _).trans ?_)
      apply le_of_eq; exact Finset.sum_congr rfl fun j _ => by rw [absMul,absMul]
    _ ≤ (∫⁻ x, ∑ i, ∑ j, G i j x ∂sampleLaw O n) * (C+B*A) := by
      rw [pairSum O hf,pairSum O hg,Finset.sum_mul]
      apply Finset.sum_le_sum; intro i _
      rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro j _
      refine removePair i j (G i j) (hg i j) ?_ ?_ Z W hZ hW ha hb hc
      · intro x k d y
        have he : (fun a => (Function.update x k (d,y) a).D) = (fun a => (Function.update x k (d,0) a).D) := by
          funext a; by_cases h : a = k <;> simp [h,Obs.D]
        have hu (a) := congrFun he a
        simp only [G,L,hu]
      · intro x h
        rcases h with h|h
        · simp [G,L,leverage,hlocal _ h,absE]
        · simp [G,L,leverage,hlocal _ h,absE]
    _ ≤ _ := by
      apply mul_le_mul_left
      apply lintegral_mono; intro x
      have hsum' (i) : ∑ j, G i j x = ENNReal.ofReal (∑ j, |L i j x|) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)).symm
      simp only [hsum']
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (leverageBound _ _ (fun _ => hw0 _))

private theorem totalWeight (n : ℕ) (hn : 0 < n) (O : Design q) (w : ℝ → ℝ)
    (hw : Measurable w) (hw0 : ∀ d, 0 ≤ w d) :
    (∫⁻ x : Sample q n, ENNReal.ofReal (2 * ∑ i, (n:ℝ)⁻¹ * w (x i).D) ∂sampleLaw O n) =
      ENNReal.ofReal 2 * ∫⁻ d, ENNReal.ofReal (w d) ∂O.lawD := by
  let := lawD_prob O
  haveI : IsProbabilityMeasure O.law := by unfold Design.law; infer_instance
  let F := fun o : Obs q => ENNReal.ofReal (w o.D)
  have hm : Measurable F := (hw.comp measurable_fst).ennreal_ofReal
  have hi (i : Fin n) : (∫⁻ x, F (x i) ∂sampleLaw O n) = ∫⁻ d, ENNReal.ofReal (w d) ∂O.lawD := by
    have he := (measurePreserving_eval (fun _ : Fin n => O.law) i).map_eq
    have he' := lintegral_map (μ := sampleLaw O n) hm (measurable_pi_apply i)
    rw [show (sampleLaw O n).map (Function.eval i) = O.law from he] at he'
    rw [← he',Design.law,Measure.lintegral_compProd hm]
    simp [F,Obs.D]
  simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (hw0 _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  change (∫⁻ x, ENNReal.ofReal 2 * ∑ i, ENNReal.ofReal (n:ℝ)⁻¹ * F (x i) ∂sampleLaw O n) = _
  simp only [← Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (f := fun (i : Fin n) (x : Sample q n) => F (x i)) (fun i _ => hm.comp (measurable_pi_apply i))]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc (ENNReal.ofReal _ : ENNReal) (n:ENNReal),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)⁻¹), inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]

end Product

private def wtBase (K : ℝ → ℝ) (d h : ℝ) := wt K Side.minus d h 0
private theorem wEq (T : Tuning) (o : Obs q) :
    T.wt Side.minus T.h o = wtBase T.K T.dstar T.h o.D := by
  rw [wtBase,wt,pow_zero,mul_one]; rfl
private def cross (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) :=
  Tuning.avg n fun i => (T.wt Side.minus T.h (x i) * (x i).Z j) • T.R1 (x i)
private def fit (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (j k : Fin q) :=
  cross T x n j ⬝ᵥ T.llCoef Side.minus x n (fun o => o.W k)

private theorem splitQ (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (j k : Fin q) :
    T.QminusAvg x n j k = (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n,
      wtBase T.K T.dstar T.h (x i).D * ((x i).Z j * (x i).W k)) - fit T x n j k := by
  simp only [Tuning.QminusAvg,Tuning.avg,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    vecMulVec_apply,Tuning.Wperp,fit,cross,smul_dotProduct,sum_dotProduct,wEq,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; ring

private theorem fitAsSum (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (j k : Fin q) :
    fit T x n j k = correction (fun d => (n:ℝ)⁻¹ * wtBase T.K T.dstar T.h d)
      (fun d => (d-T.dstar)/T.h) (fun y => y.2.2.1 j) (fun y => y.2.1 k) (fun i : Fin n => x i.val) := by
  let w := fun i : Fin n => (n:ℝ)⁻¹ * wtBase T.K T.dstar T.h (x i.val).D
  let t := fun i : Fin n => ((x i.val).D-T.dstar)/T.h
  have he : T.GammaHat1 Side.minus x n = sampleGram w t := by
    rw [Tuning.GammaHat1,Tuning.avg,← Fin.sum_univ_eq_sum_range,Finset.smul_sum,sampleGram]
    apply Finset.sum_congr rfl
    intro i _; rw [wEq,smul_smul]; rfl
  rw [fit,cross,Tuning.llCoef,he,Tuning.avg,Tuning.avg,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,Finset.smul_sum,Finset.smul_sum,mulVec_sum,sum_dotProduct,correction]
  apply Finset.sum_congr rfl
  intro i _; rw [dotProduct_sum]; apply Finset.sum_congr rfl
  intro l _
  simp only [smul_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,leverage,wEq]
  simp only [w,t,Tuning.R1,basis,Obs.Z,Obs.W]
  ring

private theorem localWeight (hk : Assumption8 K) (O : Design q) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∉ Dnbhd O.dstar ε, wtBase K O.dstar (h n) d = 0 := by
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hs := (show Tendsto (fun n => h n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds he)
  filter_upwards [hs,hh.eventually self_mem_nhdsWithin] with n hn hp d hd
  change h n * R < ε at hn
  change 0 < h n at hp
  by_cases hx : d < O.dstar
  · have hle : d ≤ O.dstar-ε := le_of_not_gt (fun h => hd (Or.inl ⟨h,hx⟩))
    have hr : R < |d-O.dstar|/h n := by rw [lt_div_iff₀ hp,abs_of_neg (sub_neg.mpr hx)]; nlinarith
    simp [wtBase,wt,Tuning.wt,Obs.D,hR _ (hr.trans_le (le_abs_self _))]
  · simp [wtBase,wt,Tuning.wt,Tuning.sideInd,Obs.D,hx]

private theorem fitZero (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hp : ∀ n, 0 < h n)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t)))
    (hz : O.fSide Side.minus * kgam K Side.minus 0 1 = 0)
    (hi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (j k : Fin q) :
    ConvInProb P (fun n ω => fit ⟨K,O.dstar,h n,h n⟩ (path X ω) n j k) 0 := by
  let := lawD_prob O
  let Z := fun y : Mark q => y.2.2.1 j
  let W := fun y : Mark q => y.2.1 k
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hW : Measurable W := by unfold W; fun_prop
  obtain ⟨A,hA,ha⟩ := markBound Z hZ (fun d hd => (hi d hd).2.2.1 j) (hui.2.2.1 j)
  obtain ⟨B,hB,hb⟩ := markBound W hW (fun d hd => (hi d hd).2.1 k) (hui.2.1 k)
  obtain ⟨C,hC,hc⟩ := markBound (fun y => Z y * W y) (hZ.mul hW)
    (fun d hd => (hi d hd).2.2.2.1 j k) (hui.2.2.2.1 j k)
  let w := fun n => wtBase K O.dstar (h n)
  let t := fun n d => (d-O.dstar)/h n
  have hm n : Measurable (w n) := wtMeas hk _ _ _ _
  have ht n : Measurable (t n) := by unfold t; fun_prop
  have hw n d : 0 ≤ w n d := by
    have h := wtAbs hk Side.minus 0 O.dstar d (hp n)
    simp only [sg,pow_zero,one_mul] at h
    exact (abs_nonneg _).trans_eq h
  have hew := wtLimit O hk Side.minus 0 hh he hl (fun _ _ => 1) (fun _ => measurable_const)
    ⟨1,Eventually.of_forall fun _ _ _ => by simp⟩ 1 (fun _ _ => tendsto_const_nhds)
  simp only [mul_one,hz] at hew
  have hmean : Tendsto (fun n => ∫⁻ d, ENNReal.ofReal (w n d) ∂O.lawD) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal hew
    rw [ENNReal.ofReal_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    obtain ⟨L,hL⟩ := wtBound hk Side.minus 0
    have hiw : Integrable (w n) O.lawD := (integrable_const (L/h n)).mono' (hm n).aestronglyMeasurable
      (Eventually.of_forall fun d => by rw [Real.norm_eq_abs]; exact hL _ _ _ (hp n))
    exact ofReal_integral_eq_lintegral_ofReal hiw (Eventually.of_forall (hw n))
  intro δ hδ
  have hd : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have hfin : C+B*A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC,ENNReal.mul_ne_top hB hA⟩
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul hmean (Or.inr (by finiteness : ENNReal.ofReal 2 ≠ ⊤)))
    (Or.inr hfin)) (Or.inr (ENNReal.inv_ne_top.mpr hd))
  simp only [mul_zero,zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [localWeight hk O hh he, eventually_gt_atTop 0] with n hn hn'
  let u := fun d => (n:ℝ)⁻¹ * w n d
  have hu : Measurable u := measurable_const.mul (hm n)
  let F := fun x : Sample q n => absE (correction u (t n) Z W x)
  have hF : Measurable F := (corrMeas u (t n) hu (ht n) Z W hZ hW).abs.ennreal_ofReal
  let Y := fun ω (i : Fin n) => X i.val ω
  have hY : Measurable Y := measurable_pi_lambda _ fun i => hX.2.1 i.val
  have hbnd : (∫⁻ x, F x ∂sampleLaw O n) ≤
      (ENNReal.ofReal 2 * ∫⁻ d, ENNReal.ofReal (w n d) ∂O.lawD) * (C+B*A) := by
    rw [← totalWeight n hn' O (w n) (hm n) (hw n)]
    exact corrBound u (t n) hu (ht n) (fun d => mul_nonneg (by positivity) (hw n d))
      (fun d hd => by unfold u w; rw [hn d hd,mul_zero]) Z W hZ hW ha hb hc
  refine le_trans (measure_mono ?_) (le_trans (meas_ge_le_lintegral_div (μ := P)
    (hF.comp hY).aemeasurable hd ENNReal.ofReal_ne_top) ?_)
  · intro ω hω
    change δ ≤ |fit _ _ _ _ _ - 0| at hω
    rw [sub_zero,fitAsSum] at hω
    exact ENNReal.ofReal_le_ofReal hω
  · simp only [Function.comp_apply]
    rw [← lintegral_map hF hY,show P.map Y = sampleLaw O n from sampleMap hX n,div_eq_mul_inv]
    exact mul_le_mul_left hbnd _

private theorem rowLimit (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t))) (f : Mark q → ℝ)
    (hm : Measurable f) (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable f (O.obs d))
    (hui : O.UIOn f (Dnbhd O.dstar ε))
    (hlim : HasSideLim Side.minus (fun t => O.condE f (O.dstar+t))) :
    Tendsto (fun z : ℕ × Ω => let T := (⟨K,O.dstar,h z.1,h z.1⟩ : Tuning)
      Tuning.avg z.1 (fun i => (T.wt Side.minus T.h (X i z.2) * f (X i z.2).2) • T.R1 (X i z.2)))
      (probable P) (𝓝 (fun i : Fin 2 => O.fSide Side.minus * kgam K Side.minus i.val 1 *
        sideLim Side.minus (fun t => O.condE f (O.dstar+t)))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
    fin_cases a <;> simp [Tuning.R1]
  have ht := cp.mp (weighted hX hk hh hnh Side.minus he hl i.val f hm hi hui hlim)
  simpa only [Tuning.avg,Tuning.wt,r,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    wt,Obs.D,mul_assoc,mul_comm,mul_left_comm] using! ht

private theorem gramLimit (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t))) :
    Tendsto (fun z : ℕ × Ω => (⟨K,O.dstar,h z.1,h z.1⟩ : Tuning).GammaHat1 Side.minus (path X z.2) z.1)
      (probable P) (𝓝 (O.Gamma1 K Side.minus)) := by
  refine matLim (G := fun n ω => (⟨K,O.dstar,h n,h n⟩ : Tuning).GammaHat1 Side.minus (path X ω) n) ?_
  intro i j
  have hconst : (fun t => O.condE (fun _ => 1) (O.dstar+t)) = fun _ => 1 := by
    ext; simp [Design.condE]
  have ht := weighted hX hk hh hnh Side.minus he hl (i.val+j.val) (fun _ => 1) measurable_const
    (fun _ _ => integrable_const _) (by intro η hη; refine ⟨1,fun d _ => ?_⟩; simpa)
    (by rw [hconst]; exact ⟨1,tendsto_const_nhds⟩)
  have hi : (sideFilter Side.minus).NeBot := by unfold sideFilter; infer_instance
  have heq : limUnder (sideFilter Side.minus) (fun _ => (1:ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
  have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
    fin_cases a <;> simp [Tuning.R1]
  simp only [hconst,sideLim,heq,mul_one] at ht
  simpa only [Tuning.GammaHat1,Tuning.avg,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    vecMulVec_apply,r,Design.Gamma1,Matrix.of_apply,Tuning.wt,path,wt,Obs.D,mul_assoc,pow_add] using! ht

private theorem regularFit (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t)))
    (hi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (j k : Fin q)
    (hz : HasSideLim Side.minus (O.muZ j)) (hw : HasSideLim Side.minus (O.muW k))
    (hne : O.fSide Side.minus * kgam K Side.minus 0 1 ≠ 0) :
    Tendsto (fun z : ℕ × Ω => fit ⟨K,O.dstar,h z.1,h z.1⟩ (path X z.2) z.1 j k) (probable P)
      (𝓝 (O.fSide Side.minus * kgam K Side.minus 0 1 * O.muZ0 Side.minus j * O.muW0 Side.minus k)) := by
  have hG := gramLimit hX hk he hh hnh hl
  have hinv := gramUnit (O := O) hk hne
  have hZ := rowLimit hX hk he hh hnh hl (fun y => y.2.2.1 j) (by fun_prop)
    (fun d hd => (hi d hd).2.2.1 j) (hui.2.2.1 j) hz
  have hW := rowLimit hX hk he hh hnh hl (fun y => y.2.1 k) (by fun_prop)
    (fun d hd => (hi d hd).2.1 k) (hui.2.1 k) hw
  let b : Fin 2 → ℝ := ![O.muW0 Side.minus k,0]
  have heq : (fun i : Fin 2 => O.fSide Side.minus * kgam K Side.minus i.val 1 *
      sideLim Side.minus (fun t => O.condE (fun y => y.2.1 k) (O.dstar+t))) = O.Gamma1 K Side.minus *ᵥ b := by
    funext i
    simp only [b,Design.Gamma1,mulVec,dotProduct,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,add_zero,Fin.val_zero]
    rfl
  rw [heq] at hW
  have hβ := invLim hG hinv hW
  rw [mulVec_mulVec,nonsing_inv_mul _ hinv,one_mulVec] at hβ
  have hf := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_pi_nhds.mp hZ i).mul (tendsto_pi_nhds.mp hβ i)
  simp only [Fin.sum_univ_two,b,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,add_zero] at hf
  simpa only [fit,cross,Tuning.llCoef,dotProduct,Fin.sum_univ_two,path,Obs.Z,Obs.W,
    Design.muZ0,Design.muZ,Fin.val_zero] using! hf

private theorem covarianceLimit (O : Design q) (j k : Fin q)
    (hz : HasSideLim Side.minus (O.muZ j)) (hw : HasSideLim Side.minus (O.muW k))
    (hzw : HasSideLim Side.minus (O.muZW j k)) :
    O.covZW Side.minus j k = O.muZW0 Side.minus j k - O.muZ0 Side.minus j * O.muW0 Side.minus k := by
  have : (sideFilter Side.minus).NeBot := by unfold sideFilter; infer_instance
  exact ((oneSide hzw).sub ((oneSide hz).mul (oneSide hw))).limUnder_eq

private theorem fitLimit (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hp : ∀ n, 0 < h n)
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t)))
    (hi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (j k : Fin q)
    (hz : HasSideLim Side.minus (O.muZ j)) (hw : HasSideLim Side.minus (O.muW k)) :
    ConvInProb P (fun n ω => fit ⟨K,O.dstar,h n,h n⟩ (path X ω) n j k)
      (O.fSide Side.minus * kgam K Side.minus 0 1 * O.muZ0 Side.minus j * O.muW0 Side.minus k) := by
  by_cases h0 : O.fSide Side.minus * kgam K Side.minus 0 1 = 0
  · simp only [h0,zero_mul]
    exact fitZero hX hk he hh hp hl h0 hi hui j k
  · exact cp.mpr (regularFit hX hk he hh hnh hl hi hui j k hz hw h0)

private theorem rawLimit (hX : IsIIDSample P X O) (hk : Assumption8 K) (he : 0 < ε)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hl : HasSideLim Side.minus (fun t => O.fD (O.dstar+t)))
    (hi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (j k : Fin q)
    (hzw : HasSideLim Side.minus (O.muZW j k)) :
    ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wtBase K O.dstar (h n) (X i ω).D * ((X i ω).Z j * (X i ω).W k))
      (O.fSide Side.minus * kgam K Side.minus 0 1 * O.muZW0 Side.minus j k) := by
  exact weighted hX hk hh hnh Side.minus he hl 0 (fun y => y.2.2.1 j * y.2.1 k)
    (by fun_prop) (fun d hd => (hi d hd).2.2.2.1 j k) (hui.2.2.2.1 j k) hzw

private theorem difference {a b : ℝ} {f g u : ℕ → Ω → ℝ} (hf : ConvInProb P f a)
    (hg : ConvInProb P g b) (hu : ∀ n ω, u n ω = f n ω - g n ω) :
    ConvInProb P u (a - b) := by
  rw [show u = (fun n ω => f n ω - g n ω) from funext fun n => funext (hu n)]
  exact cp.mpr ((cp.mp hf).sub (cp.mp hg))

private theorem targetLimit (O : Design q) (hk : Assumption8 K) (j k : Fin q)
    (hz : HasSideLim Side.minus (O.muZ j)) (hw : HasSideLim Side.minus (O.muW k))
    (hzw : HasSideLim Side.minus (O.muZW j k)) :
    ((O.fSide Side.minus * ∫ u in Ioi (0:ℝ), K u) • O.covZW Side.minus) j k =
      O.fSide Side.minus * kgam K Side.minus 0 1 * O.muZW0 Side.minus j k -
      O.fSide Side.minus * kgam K Side.minus 0 1 * O.muZ0 Side.minus j * O.muW0 Side.minus k := by
  rw [Matrix.smul_apply,smul_eq_mul,← boxReflect hk,covarianceLimit O j k hz hw hzw,mul_sub,mul_assoc _ (O.muZ0 Side.minus j)]

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : HasSideLim Side.minus (fun t => O.fD (O.dstar + t)) ∧
      (∀ j, HasSideLim Side.minus (O.muW j)) ∧ (∀ j, HasSideLim Side.minus (O.muZ j)) ∧
      ∀ j k, HasSideLim Side.minus (O.muZW j k)) :
    ConvInProbMat P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).QminusAvg (path X ω) n)
      ((O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u) • O.covZW Side.minus) := by
  have hh : Tendsto hn atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh0,Eventually.of_forall hpos⟩
  intro j k
  rw [targetLimit O h8 j k (hlim.2.2.1 j) (hlim.2.1 k) (hlim.2.2.2 j k)]
  exact difference (rawLimit hX h8 hε hh hnh hlim.1 hmi hui j k (hlim.2.2.2 j k))
    (fitLimit hX h8 hε hh hpos hnh hlim.1 hmi hui j k (hlim.2.2.1 j) (hlim.2.1 k))
    (fun n ω => splitQ ⟨K,O.dstar,hn n,hn n⟩ (path X ω) n j k)
