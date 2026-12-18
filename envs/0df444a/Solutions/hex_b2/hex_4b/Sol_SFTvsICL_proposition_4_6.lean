-- Prove2me | solution 1 for SFTvsICL.proposition_4_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:45:02.179048+00:00
-- url     : https://prove2.me/submissions/5120e3c6-53a6-4d26-9c8f-d601bcdfbfe9

import Mathlib
import Theorems.hex_df.hex_fe.Thm_SFTvsICL_proposition_d_3
import Theorems.hex_11.hex_89.Thm_SFTvsICL_proposition_f_2

open SFTvsICL Set MeasureTheory ProbabilityTheory
open scoped NNReal

open scoped ENNReal
noncomputable section

private def sd (t : UserType) (j H : ℝ) := Real.sqrt (2 * t.sigt ^ 2 * t.d * j / H)
private def idm (t : UserType) (i H : ℝ) :=
  max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * i / H) - 2 * t.sigt ^ 2 * i / t.zeta)
private def demand (i j : ℝ) (x : Action) := rates i j x.1 * (x.2 : ℝ)
private def opt (t : UserType) (i j H : ℝ) (x : Action) :=
  ∀ y : Action, cost42 t i j x.1 H x.2 ≤ cost42 t i j y.1 H y.2

private lemma zpos {t : UserType} (ht : IsFeasibleType t) : 0 < t.zeta := by
  obtain ⟨_, _, _, _, _, _, hp, htau⟩ := ht
  unfold UserType.zeta
  positivity

private lemma dorder {t : UserType} {i j H : ℝ} (ht : IsFeasibleType t) (hi : 0 < i)
    (hj : i < j) (hH : 0 < H) : idm t i H < sd t j H := by
  have hz := zpos ht
  obtain ⟨hd, hr, hrd, _, hs, _⟩ := ht
  have hj' := hi.trans hj
  unfold idm sd
  refine max_lt (by positivity) (lt_of_le_of_lt (sub_le_self _ (by positivity)) ?_)
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mul_le_mul_of_nonneg_left hrd (by positivity)) hj hi.le (by positivity)) hH)

private lemma scaled (a R H : ℝ) (hR : 0 < R) (hH : 0 < H) :
    R * Real.sqrt (a / (R * H)) = Real.sqrt (a * R / H) := by
  rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  rw [Real.sqrt_sq hR.le]
  field_simp

private lemma optimalDemand {t : UserType} {i j H : ℝ} (ht : IsFeasibleType t) (hi : 0 < i)
    (hj : i < j) (hH : 0 < H) {x : Action} (hx : opt t i j H x) :
    (demand i j x = sd t j H ∧ Phi t i j .SFT H ≤ Phi t i j .ICL H) ∨
    (demand i j x = idm t i H ∧ Phi t i j .ICL H ≤ Phi t i j .SFT H) := by
  have hj' := hi.trans hj
  obtain ⟨hs, hi', _⟩ := proposition_d_3 t ht i j hi hj' H hH
  have ho : IsOptN t i j x.1 H x.2 := fun n => hx (x.1, n)
  have he (a : Alg) : Phi t i j x.1 H ≤ Phi t i j a H :=
    le_iInf fun n => (iInf_le _ x.2).trans (hx (a,n))
  rcases x with ⟨a,n⟩
  cases a
  · refine Or.inr ⟨?_, he _⟩
    change i * (n : ℝ) = _
    rw [(hi' n).mp ho, mul_max_of_nonneg _ _ hi.le, mul_zero, mul_sub, scaled _ _ _ hi hH,
      mul_div_assoc', mul_comm i]
    rfl
  · refine Or.inl ⟨?_, he _⟩
    change j * (n : ℝ) = _
    rw [(hs n).mp ho, scaled _ _ _ hj' hH]
    rfl

private lemma homBounds {t : UserType} {i j p : ℝ} {R : ℝ≥0} (h : IsEqCong t i j p R)
    {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : ∀ x, opt t i j (p + (R : ℝ)^2) x → a ≤ demand i j x ∧ demand i j x ≤ b) :
    a ≤ (R : ℝ) ∧ (R : ℝ) ≤ b := by
  obtain ⟨π,hπ,ho,he⟩ := h
  change ∀ᵐ u ∂Measure.dirac (), ∀ᵐ x ∂π u, x ∈ (homGame t i j p).BR u R at ho
  rw [ae_dirac_eq, Filter.eventually_pure] at ho
  change (∫⁻ u, ∫⁻ x, ENNReal.ofReal (demand i j x) ∂π u ∂Measure.dirac ()) = R at he
  rw [lintegral_dirac] at he
  have hc (v : ℝ) : (∫⁻ _ : Action, ENNReal.ofReal v ∂π ()) = ENNReal.ofReal v := by
    simp [lintegral_const]
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (R : ℝ) from R.2), ← ENNReal.ofReal_le_ofReal_iff hb,
    ENNReal.ofReal_coe_nnreal, ← he, ← hc a, ← hc b]
  constructor
  · exact lintegral_mono_ae (ho.mono fun x hx => ENNReal.ofReal_le_ofReal
      (hk x fun y => hx.2 y (Set.mem_univ _)).1)
  · exact lintegral_mono_ae (ho.mono fun x hx => ENNReal.ofReal_le_ofReal
      (hk x fun y => hx.2 y (Set.mem_univ _)).2)

private lemma homDemand {t : UserType} {i j p : ℝ} {R : ℝ≥0} (ht : IsFeasibleType t)
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) (h : IsEqCong t i j p R) :
    let H := p + (R : ℝ)^2
    (R : ℝ) ≤ sd t j H ∧ idm t i H ≤ (R : ℝ) ∧
    (Phi t i j .SFT H < Phi t i j .ICL H → (R : ℝ) = sd t j H) ∧
    (Phi t i j .ICL H < Phi t i j .SFT H → (R : ℝ) = idm t i H) := by
  let H := p + (R : ℝ)^2
  have hH : 0 < H := by unfold H; positivity
  have hs : 0 ≤ sd t j H := Real.sqrt_nonneg _
  have hi' : 0 ≤ idm t i H := le_max_left _ _
  have hd := dorder ht hi hj hH
  have bounds := homBounds h hi' hs (by
    intro x hx
    rcases optimalDemand ht hi hj hH hx with ⟨he,_⟩ | ⟨he,_⟩ <;> rw [he] <;> exact ⟨by linarith, by linarith⟩)
  refine ⟨bounds.2, bounds.1, fun hl => le_antisymm bounds.2 ?_, fun hl => le_antisymm ?_ bounds.1⟩
  · exact (homBounds h hs hs (fun _ hx => by
      have he := ((optimalDemand ht hi hj hH hx).resolve_right fun h' => hl.not_ge h'.2).1
      exact ⟨he.ge,he.le⟩)).1
  · exact (homBounds h hi' hi' (fun _ hx => by
      have he := ((optimalDemand ht hi hj hH hx).resolve_left fun h' => hl.not_ge h'.2).1
      exact ⟨he.ge,he.le⟩)).2

private def ds (t : UserType) := 2*Real.sqrt (2*t.sigt^2*t.d)
private def di (t : UserType) := 2*Real.sqrt (2*t.sigt^2*t.r)
private def kk (t : UserType) := Real.sqrt (t.r*t.zeta^2/(2*t.sigt^2))
private def cc (t : UserType) := 2*t.sigt^2/t.zeta
private def penalty (t : UserType) (x : ℝ) := cc t * (max 0 (kk t - x))^2
private def ci (t : UserType) (x : ℝ) := (t.d-t.r)*t.tau + t.r*t.zeta - penalty t x
private def gap (t : UserType) (i j H : ℝ) := ds t * Real.sqrt j * Real.sqrt H - ci t (Real.sqrt i * Real.sqrt H)

private lemma constants {t : UserType} (ht : IsFeasibleType t) :
    0 < ds t ∧ 0 ≤ di t ∧ di t ≤ ds t ∧ 0 < cc t ∧ 0 ≤ kk t ∧
    cc t * kk t ^ 2 = t.r*t.zeta ∧ 2*cc t * kk t = di t := by
  have hz := zpos ht
  obtain ⟨hd,hr,hrd,_,hs,_⟩ := ht
  unfold ds di cc kk
  refine ⟨by positivity, by positivity, mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrd (by positivity))) (by positivity),
    by positivity, by positivity, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow 2 (Real.sqrt _),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp

private lemma ci_bound {t : UserType} (ht : IsFeasibleType t) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ci t y - ci t x ≤ di t * (y-x) := by
  obtain ⟨_,_,_,hc,hk,_,he⟩ := constants ht
  unfold ci penalty
  rw [← he]
  have hu : max 0 (kk t - x) ≤ kk t := max_le hk (by linarith)
  have hv : max 0 (kk t - y) ≤ kk t := max_le hk (by linarith)
  have hu' := le_max_left (0:ℝ) (kk t-x)
  have hv' := le_max_left (0:ℝ) (kk t-y)
  have hdiff : max 0 (kk t-x) - max 0 (kk t-y) ≤ y-x := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith [le_max_right (0:ℝ) (kk t-y)])
  have hprod := mul_le_mul hdiff (add_le_add hu hv) (add_nonneg hu' hv') (sub_nonneg.mpr h)
  linear_combination cc t * hprod

private lemma gap_strict {t : UserType} (ht : IsFeasibleType t) {i j : ℝ}
    (hi : 0 < i) (hj : i < j) : StrictMonoOn (gap t i j) (Ici 0) := by
  obtain ⟨hd,_,hr,_⟩ := constants ht
  intro x hx y _ hxy
  have hxy' := Real.sqrt_lt_sqrt (show 0 ≤ x from hx) hxy
  have h := ci_bound ht (by positivity : 0 ≤ Real.sqrt i * Real.sqrt x)
    (mul_le_mul_of_nonneg_left hxy'.le (Real.sqrt_nonneg i))
  have h' := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr (Real.sqrt_lt_sqrt hi.le hj) (Real.sqrt_nonneg i) hd
  unfold gap
  linear_combination h + mul_lt_mul_of_pos_right h' (sub_pos.mpr hxy')

private lemma gap_phi {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) : psi t i j H = (gap t i j H : EReal) := by
  obtain ⟨_,_,hS,hI⟩ := proposition_d_3 t ht i j hi hj H hH
  obtain ⟨_,_,_,hc,hk,hk2,he⟩ := constants ht
  have hd := ht.1
  have hr := ht.2.1
  have hs := ht.2.2.2.2.1
  rw [psi,hS,hI,← EReal.coe_sub,EReal.coe_eq_coe_iff]
  unfold gap
  have hs' : 2*Real.sqrt (2*t.sigt^2*t.d*j*H) = ds t * Real.sqrt j * Real.sqrt H := by
    unfold ds
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have hi' : 2*Real.sqrt (2*t.r*t.sigt^2*i*H) = di t * (Real.sqrt i * Real.sqrt H) := by
    unfold di
    rw [mul_right_comm 2 t.r (t.sigt^2), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  rw [hs', hi']
  have hcut : t.r*t.zeta^2/(2*t.sigt^2) ≤ i*H ↔ kk t ≤ Real.sqrt i * Real.sqrt H := by
    unfold kk
    rw [← Real.sqrt_mul hi.le, Real.sqrt_le_sqrt_iff (by positivity)]
  unfold ci penalty
  split_ifs with h
  · rw [max_eq_left (sub_nonpos.mpr (hcut.mp h))]
    ring
  · rw [max_eq_right (sub_nonneg.mpr (lt_of_not_ge (mt hcut.mpr h)).le), ← he]
    have he' : (Real.sqrt i * Real.sqrt H)^2 = i*H := by rw [mul_pow, Real.sq_sqrt hi.le,Real.sq_sqrt hH.le]
    change _ - (_ + (_ - i * cc t * H)) = _
    linear_combination -hk2 - cc t * he'

private lemma costSigns {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) :
    (Phi t i j .SFT H ≤ Phi t i j .ICL H ↔ gap t i j H ≤ 0) ∧
    (Phi t i j .ICL H ≤ Phi t i j .SFT H ↔ 0 ≤ gap t i j H) := by
  have h := gap_phi ht hi hj hH
  obtain ⟨_,_,hS,hI⟩ := proposition_d_3 t ht i j hi hj H hH
  rw [psi,hS,hI,← EReal.coe_sub,EReal.coe_eq_coe_iff] at h
  rw [hS,hI,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,← h]
  exact ⟨sub_nonpos.symm, sub_nonneg.symm⟩

private lemma sd_anti {t : UserType} (ht : IsFeasibleType t) {j : ℝ} (hj : 0 < j) :
    AntitoneOn (sd t j) (Ioi 0) := by
  have hd := ht.1
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hx hxy)

private lemma idm_anti {t : UserType} (ht : IsFeasibleType t) {i : ℝ} (hi : 0 < i) :
    AntitoneOn (idm t i) (Ioi 0) := by
  have hr := ht.2.1
  intro x hx y _ hxy
  exact max_le_max le_rfl (sub_le_sub (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (by positivity) hx hxy)) le_rfl)

private lemma actionExists {t : UserType} (ht : IsFeasibleType t) {i j H : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hH : 0 < H) (a : Alg)
    (ha : ∀ b, Phi t i j a H ≤ Phi t i j b H) :
    ∃ x, opt t i j H x ∧ demand i j x = (match a with | .SFT => sd t j H | .ICL => idm t i H) := by
  obtain ⟨hS,hI,_⟩ := proposition_d_3 t ht i j hi hj H hH
  have make (n : ℝ≥0) (hn : IsOptN t i j a H n) : opt t i j H (a,n) :=
    fun y => (le_iInf hn).trans ((ha y.1).trans (iInf_le _ y.2))
  cases a
  · refine ⟨(.ICL,⟨_,le_max_left _ _⟩), make _ ((hI _).mpr rfl), ?_⟩
    change i * max 0 (Real.sqrt (2*t.sigt^2*t.r/(i*H)) - 2*t.sigt^2/t.zeta) = idm t i H
    rw [mul_max_of_nonneg _ _ hi.le, mul_zero, mul_sub, scaled _ _ _ hi hH, mul_div_assoc', mul_comm i]
    rfl
  · refine ⟨(.SFT,⟨_,Real.sqrt_nonneg _⟩), make _ ((hS _).mpr rfl), ?_⟩
    exact scaled _ _ _ hj hH

private def peak (t : UserType) (p j : ℝ) := (p + Real.sqrt (p^2 + 8*t.sigt^2*t.d*j))/2
private def testGap (t : UserType) (p i j : ℝ) := gap t i j (peak t p j)

private lemma peak_le {t : UserType} (ht : IsFeasibleType t) {p : ℝ} (hp : 0 < p)
    {j : ℝ} (hj : 0 ≤ j) : p ≤ peak t p j := by
  have hd := ht.1
  have hv : p ≤ Real.sqrt (p^2+8*t.sigt^2*t.d*j) := by
    rw [Real.le_sqrt hp.le (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  unfold peak
  linarith

private lemma peak_mono {t : UserType} (ht : IsFeasibleType t) (p : ℝ) : StrictMonoOn (peak t p) (Ici 0) := by
  have hd := ht.1
  have hs := ht.2.2.2.2.1
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  exact div_lt_div_of_pos_right (add_lt_add_right (Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hxy (by positivity)) _)) _) (by norm_num)

private lemma diag_mono {t : UserType} (ht : IsFeasibleType t) {p : ℝ} (hp : 0 < p)
    (hrd : t.r < t.d) : StrictMonoOn (fun x => testGap t p x x) (Ici 0) := by
  obtain ⟨hd,hr,_,_,hs,_⟩ := ht
  have ht' : IsFeasibleType t := ⟨hd,hr,hrd.le,by assumption,hs,by assumption⟩
  have hsd : di t < ds t := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hrd (by positivity))) (by positivity)
  intro x hx y hy hxy
  have hxy' : Real.sqrt x * Real.sqrt (peak t p x) < Real.sqrt y * Real.sqrt (peak t p y) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (Real.sqrt_lt_sqrt hx hxy)
      (Real.sqrt_le_sqrt (peak_mono ht' p hx hy hxy).le) (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (hp.trans_le (peak_le ht' hp hy)))
  have hb := ci_bound ht' (by positivity) hxy'.le
  unfold testGap gap
  linear_combination hb + mul_lt_mul_of_pos_right hsd (sub_pos.mpr hxy')

private lemma gap_rate {t : UserType} (ht : IsFeasibleType t) {H i : ℝ} (hH : 0 < H) :
    StrictMonoOn (fun j => gap t i j H) (Ici 0) := by
  intro x hx y _ hxy
  unfold gap
  have hx' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt hx hxy) (constants ht).1) (Real.sqrt_pos.mpr hH)
  linarith

private lemma test_mono {t : UserType} (ht : IsFeasibleType t) {p i : ℝ} (hp : 0 < p)
    (hi : 0 < i) : StrictMonoOn (testGap t p i) (Ici i) := by
  intro x hx y _ hxy
  have hx' := hi.trans_le (show i ≤ x from hx)
  have h1 := hp.trans_le (peak_le ht hp hx'.le)
  have h2 := hp.trans_le (peak_le ht hp (hx'.trans hxy).le)
  exact (gap_rate (i:=i) ht h1 hx'.le (hx'.trans hxy).le hxy).trans
    (gap_strict ht hi (lt_of_le_of_lt hx hxy) h1.le h2.le
      (peak_mono ht p hx'.le (hx'.trans hxy).le hxy))

private lemma bigRate {t : UserType} (ht : IsFeasibleType t) {p : ℝ} (hp : 0 < p) (l : ℝ) :
    ∃ j : ℝ, l < j ∧ 0 < j ∧ ∀ i H, p ≤ H → 0 < gap t i j H := by
  have hd := (constants ht).1
  let b := ((t.d-t.r)*t.tau+t.r*t.zeta)/(ds t*Real.sqrt p)
  let j := max l (b^2)+1
  have hj : b^2 < j := (le_max_right _ _).trans_lt (lt_add_one _)
  have hj' := (sq_nonneg _).trans_lt hj
  have hb : b < Real.sqrt j := (le_abs_self b).trans_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hj)
  have h := (div_lt_iff₀ (by positivity : 0 < ds t * Real.sqrt p)).mp hb
  refine ⟨j,(le_max_left _ _).trans_lt (lt_add_one _),hj',?_⟩
  intro i H hH
  have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (show 0 ≤ ds t * Real.sqrt j by positivity)
  have hc := (constants ht).2.2.2.1
  unfold gap ci penalty
  nlinarith only [h,he,mul_nonneg hc.le (sq_nonneg (max 0 (kk t - Real.sqrt i * Real.sqrt H)))]

private lemma corner {t : UserType} (ht : IsFeasibleType t) {p : ℝ} (hp : 0 < p) :
    ∃ u : ℝ, ∀ i, 0 < i → (i < u ↔ testGap t p i i < 0) := by
  obtain ⟨hd,_,_,hc,hk,hk2,_⟩ := constants ht
  rcases ht.2.2.1.eq_or_lt with he|hrd
  · refine ⟨0, fun i hi => iff_of_false hi.not_gt (not_lt.mpr ?_)⟩
    have h := ci_bound ht (le_refl 0) (by positivity : 0 ≤ Real.sqrt i * Real.sqrt (peak t p i))
    have hc0 : ci t 0 = 0 := by unfold ci penalty; rw [sub_zero,max_eq_right hk,hk2,he]; ring
    have hl := mul_le_mul_of_nonneg_right (constants ht).2.2.1 (by positivity : 0 ≤ Real.sqrt i * Real.sqrt (peak t p i))
    unfold testGap gap
    linarith [show ds t * Real.sqrt i * Real.sqrt (peak t p i) = ds t * (Real.sqrt i * Real.sqrt (peak t p i)) by ring]
  · obtain ⟨j,_,hj,hj'⟩ := bigRate ht hp 0
    have h0 : testGap t p 0 0 ≤ 0 := by
      have hτ := ht.2.2.2.2.2.2.2
      unfold testGap gap ci penalty
      rw [Real.sqrt_zero,mul_zero,zero_mul,sub_zero,max_eq_right hk,hk2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hrd.le) hτ.le]
    have hc' : Continuous (fun x => testGap t p x x) := by unfold testGap gap peak ci penalty; fun_prop
    obtain ⟨u,hu,hue⟩ := intermediate_value_Icc hj.le hc'.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨h0,(hj' j _ (peak_le ht hp hj.le)).le⟩)
    refine ⟨u, fun i hi => ?_⟩
    change testGap t p u u = 0 at hue
    exact ((diag_mono ht hp hrd).lt_iff_lt hi.le hu.1).symm.trans (by rw [hue])

private lemma pureHom {t : UserType} {i j p H : ℝ} (h : 0 ≤ H-p) (x : Action)
    (ho : opt t i j H x) (he : demand i j x = Real.sqrt (H-p)) :
    IsEqCong t i j p ⟨Real.sqrt (H-p),Real.sqrt_nonneg _⟩ := by
  let R : ℝ≥0 := ⟨Real.sqrt (H-p),Real.sqrt_nonneg _⟩
  have hh : p + (R:ℝ)^2 = H := by change p + Real.sqrt (H-p)^2 = H; rw [Real.sq_sqrt h]; ring
  refine ⟨Kernel.const Unit (Measure.dirac x),inferInstance,?_,?_⟩
  · filter_upwards with u
    simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure]
    refine ⟨mem_univ _, fun y _ => ?_⟩
    change cost42 t i j x.1 (p+(R:ℝ)^2) x.2 ≤ cost42 t i j y.1 (p+(R:ℝ)^2) y.2
    rw [hh]
    exact ho y
  · change (∫⁻ _ : Unit, ∫⁻ y, ENNReal.ofReal (demand i j y) ∂Measure.dirac x ∂Measure.dirac ()) = (R:ℝ≥0∞)
    rw [lintegral_dirac, lintegral_dirac, he]
    change ENNReal.ofReal (R:ℝ) = (R:ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal]

private lemma peak_eq {t : UserType} (ht : IsFeasibleType t) {i j p : ℝ}
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) (R : ℝ≥0) :
    (R : ℝ) = sd t j (p + (R:ℝ)^2) ↔ p + (R:ℝ)^2 = peak t p j := by
  let H := p + (R:ℝ)^2
  have hH : 0 < H := by unfold H; positivity
  have hj' := hi.trans hj
  have hopt := (proposition_d_3 t ht i j hi hj' H hH).1
  rw [← show IsWithinFixedPt t i j p .SFT H ↔ p + (R:ℝ)^2 = peak t p j from
    (proposition_f_2 t ht i j p hi hj hp).1 H]
  constructor
  · intro h
    refine ⟨⟨_,Real.sqrt_nonneg _⟩, (hopt _).mpr rfl, ?_⟩
    change H = (j * Real.sqrt (2*t.sigt^2*t.d/(j*H)))^2 + p
    rw [scaled _ _ _ hj' hH]
    change H = sd t j H ^ 2 + p
    rw [← h,add_comm]
  · rintro ⟨n,hn,he⟩
    change H = (j*(n:ℝ))^2+p at he
    rw [(hopt n).mp hn,scaled _ _ _ hj' hH] at he
    change p+(R:ℝ)^2 = sd t j H ^ 2 + p at he
    exact (sq_eq_sq₀ (show 0 ≤ (R:ℝ) from R.2) (show 0 ≤ sd t j H from Real.sqrt_nonneg _)).mp (by linarith)

private lemma peak_realized {t : UserType} (ht : IsFeasibleType t) {i j p : ℝ}
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) (hg : testGap t p i j ≤ 0) :
    ∃ R, IsEqCong t i j p R ∧ p + (R:ℝ)^2 = peak t p j := by
  have hj' := hi.trans hj
  have hh := peak_le ht hp hj'.le
  let R : ℝ≥0 := ⟨Real.sqrt (peak t p j-p),Real.sqrt_nonneg _⟩
  have he : p+(R:ℝ)^2 = peak t p j := by
    change p+Real.sqrt (peak t p j-p)^2 = _
    rw [Real.sq_sqrt (sub_nonneg.mpr hh)]; ring
  have hd := (peak_eq ht hi hj hp R).mpr he
  rw [he] at hd
  obtain ⟨x,hx,hd'⟩ := actionExists ht hi hj' (hp.trans_le hh) .SFT (by
    intro a; cases a; exact (costSigns ht hi hj' (hp.trans_le hh)).1.mpr hg; exact le_rfl)
  exact ⟨R,pureHom (sub_nonneg.mpr hh) x hx (hd'.trans hd.symm),he⟩

private lemma peak_bound {t : UserType} (ht : IsFeasibleType t) {i j p : ℝ}
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) {R : ℝ≥0} (hr : IsEqCong t i j p R) :
    let H := p + (R:ℝ)^2
    (testGap t p i j ≤ 0 → H = peak t p j) ∧ (0 ≤ testGap t p i j → 0 ≤ gap t i j H) := by
  let H := p+(R:ℝ)^2
  have hH : 0 < H := by unfold H; positivity
  have hj' := hi.trans hj
  have hP := hp.trans_le (peak_le ht hp hj'.le)
  obtain ⟨hR,_,hs,_⟩ := homDemand ht hi hj hp hr
  have h0 (hl : gap t i j H < 0) : H = peak t p j :=
    (peak_eq ht hi hj hp R).mp (hs (lt_of_not_ge (mt (costSigns ht hi hj' hH).2.mp hl.not_ge)))
  constructor
  · intro hg
    obtain ⟨Y,_,he⟩ := peak_realized ht hi hj hp hg
    have hd := (peak_eq ht hi hj hp Y).mpr he
    rw [he] at hd
    rcases lt_trichotomy H (peak t p j) with hl|hl|hl
    · exact h0 ((gap_strict ht hi hj hH.le hP.le hl).trans_le hg)
    · exact hl
    · have hle := hR.trans ((sd_anti ht hj' hP hH hl.le).trans_eq hd.symm)
      exact False.elim (hl.not_ge ((add_le_add_right ((sq_le_sq₀ R.2 Y.2).mpr hle) p).trans_eq he))
  · intro hg
    change 0 ≤ gap t i j H
    by_contra! hl
    rw [h0 hl] at hl
    exact hl.not_ge hg

private lemma icl_exists {t : UserType} (ht : IsFeasibleType t) {i j p : ℝ}
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) (hg : 0 < gap t i j p) : ∃ R, IsEqCong t i j p R := by
  let f := fun r : ℝ => r - idm t i (p+r^2)
  have h0 : f 0 ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
  have hi' : 0 ≤ idm t i p := le_max_left _ _
  have hh : ∀ r : ℝ, 0 < p+r^2 := fun r => by positivity
  have h1 : 0 ≤ f (idm t i p) := sub_nonneg.mpr (idm_anti ht hi hp (hh _) (le_add_of_nonneg_right (sq_nonneg _)))
  have hc : Continuous f := by
    unfold f idm
    have hne : ∀ r : ℝ, p+r^2 ≠ 0 := fun r => (hh r).ne'
    fun_prop (disch := intro x; exact hne x)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hi' hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨h0,h1⟩)
  have hl := hg.le.trans ((gap_strict ht hi hj).monotoneOn hp.le (hh r).le (le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨x,hx,hd⟩ := actionExists ht hi (hi.trans hj) (hh r) .ICL (by
    intro a; cases a; exact le_rfl; exact (costSigns ht hi (hi.trans hj) (hh r)).2.mpr hl)
  have h' : demand i j x = Real.sqrt (p+r^2-p) := by
    rw [add_sub_cancel_left,Real.sqrt_sq hr.1]
    exact hd.trans (sub_eq_zero.mp he).symm
  exact ⟨_,pureHom (by linarith [sq_nonneg r]) x hx h'⟩

theorem solution (t : UserType) (ht : IsFeasibleType t) (p : ℝ) (hp : 0 < p) :
    ∃ Rth : ℝ, ∀ RI : ℝ, 0 < RI →
      (RI < Rth → ∃ Rh : ℝ, RI < Rh ∧
        EqIncreasingOn (fun x R => IsEqCong t RI x p R) (Ioc RI Rh) ∧
        EqNonconstantOn (fun x R => IsEqCong t RI x p R) (Ioc RI Rh) ∧
        EqDecreasingOn (fun x R => IsEqCong t RI x p R) (Ici Rh) ∧
        EqNonconstantOn (fun x R => IsEqCong t RI x p R) (Ici Rh)) ∧
      (Rth ≤ RI → EqDecreasingOn (fun x R => IsEqCong t RI x p R) (Ioi RI)) := by
  obtain ⟨u,hu⟩ := corner ht hp
  refine ⟨u,fun i hi => ?_⟩
  have dec (x y : ℝ) (hx : i < x) (hxy : x ≤ y) (hg : 0 ≤ testGap t p i x)
      (X Y : ℝ≥0) (hX : IsEqCong t i x p X) (hY : IsEqCong t i y p Y) : Y ≤ X := by
    have hy := hx.trans_le hxy
    apply NNReal.coe_le_coe.mp
    by_contra! h
    have h1 : 0 < p + (X:ℝ)^2 := by positivity
    have h2 : 0 < p + (Y:ℝ)^2 := by positivity
    have hlt : p+(X:ℝ)^2 < p+(Y:ℝ)^2 := add_lt_add_right (pow_lt_pow_left₀ h X.2 (by decide)) _
    have h0 := (peak_bound ht hi hx hp hX).2 hg
    have h' := (gap_strict ht hi hx h1.le h2.le hlt).trans_le
      ((gap_rate (i:=i) ht h2).monotoneOn (hi.trans hx).le (hi.trans hy).le hxy)
    have hb := (homDemand ht hi hy hp hY).2.2.2
      (lt_of_not_ge (mt (costSigns ht hi (hi.trans hy) h2).1.mp (h0.trans_lt h').not_ge))
    exact h.not_ge (hb.trans_le ((idm_anti ht hi h1 h2 hlt.le).trans (homDemand ht hi hx hp hX).2.1))
  constructor
  · intro h
    have h0 := (hu i hi).mp h
    obtain ⟨j,hj,hj',hbig⟩ := bigRate ht hp i
    have hc : Continuous (testGap t p i) := by unfold testGap gap peak ci penalty; fun_prop
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hj.le hc.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,(hbig i _ (peak_le ht hp hj'.le)).le⟩)
    have hiv : i < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact h0.ne he)
    have hl (x : ℝ) (hx : x ∈ Ioc i v) : testGap t p i x ≤ 0 :=
      ((test_mono ht hp hi).monotoneOn hx.1.le hiv.le hx.2).trans_eq he
    refine ⟨v,hiv,?_,?_,?_,?_⟩
    · intro x hx y hy hxy X Y hX hY
      have hx' := (peak_bound ht hi hx.1 hp hX).1 (hl x hx)
      have hy' := (peak_bound ht hi hy.1 hp hY).1 (hl y hy)
      have h := (peak_mono ht p).monotoneOn (hi.trans hx.1).le (hi.trans hy.1).le hxy
      exact NNReal.coe_le_coe.mp ((sq_le_sq₀ (show 0 ≤ (X:ℝ) from X.2)
        (show 0 ≤ (Y:ℝ) from Y.2)).mp (le_of_add_le_add_left (hx'.trans_le (h.trans_eq hy'.symm))))
    · obtain ⟨x,hx,hx'⟩ := exists_between hiv
      obtain ⟨X,hX,hX'⟩ := peak_realized ht hi hx hp (hl x ⟨hx,hx'.le⟩)
      obtain ⟨Y,hY,hY'⟩ := peak_realized ht hi hiv hp he.le
      refine ⟨x,⟨hx,hx'.le⟩,v,⟨hiv,le_rfl⟩,X,Y,hX,hY,?_⟩
      rintro rfl
      exact (peak_mono ht p (hi.trans hx).le (hi.trans hiv).le hx').ne (hX'.symm.trans hY')
    · intro x hx y _ hxy
      exact dec x y (hiv.trans_le hx) hxy (he.ge.trans
        ((test_mono ht hp hi).monotoneOn hiv.le (hiv.le.trans hx) hx))
    · obtain ⟨j,hvj,hj',hj''⟩ := bigRate ht hp v
      obtain ⟨X,hX,hX'⟩ := peak_realized ht hi hiv hp he.le
      obtain ⟨Y,hY⟩ := icl_exists ht hi (hiv.trans hvj) hp (hj'' i p le_rfl)
      refine ⟨v,mem_Ici.mpr le_rfl,j,hvj.le,X,Y,hX,hY,?_⟩
      rintro rfl
      have hH : 0 < p+(X:ℝ)^2 := by positivity
      have hD := (homDemand ht hi (hiv.trans hvj) hp hY).2.2.2
        (lt_of_not_ge (mt (costSigns ht hi hj' hH).1.mp (hj'' i _
          (le_add_of_nonneg_right (sq_nonneg (X:ℝ)))).not_ge))
      exact (dorder ht hi hiv hH).ne (hD.symm.trans ((peak_eq ht hi hiv hp X).mpr hX'))
  · intro h x hx y _ hxy
    have h0 := not_lt.mp (mt (hu i hi).mpr h.not_gt)
    exact dec x y hx hxy (h0.trans ((test_mono ht hp hi).monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le))
