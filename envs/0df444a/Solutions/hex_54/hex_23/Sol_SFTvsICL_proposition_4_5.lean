-- Prove2me | solution 1 for SFTvsICL.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:43:32.580417+00:00
-- url     : https://prove2.me/submissions/b26dedf2-344c-4d29-b3af-19f7b9416a90

import Mathlib
import Theorems.hex_df.hex_fe.Thm_SFTvsICL_proposition_d_3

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

private lemma rootFactor (x a b H : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (2*x^2*a*b/H) = x * Real.sqrt (2*a*b/H) := by
  rw [show 2*x^2*a*b/H = x^2*(2*a*b/H) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]

private lemma fullCover {t : UserType} {i j H : ℝ} (ht : IsFeasibleType t) (h : t.r = t.d)
    (hi : 0 < i) (hj : i < j) (hH : 0 < H) : Phi t i j .ICL H < Phi t i j .SFT H := by
  have hz := zpos ht
  have hd := ht.1
  have hs := ht.2.2.2.2.1
  have hj' := hi.trans hj
  let n := Real.sqrt (2*t.sigt^2*t.d/(j*H))
  have hn : 0 < n := by unfold n; positivity
  let N : ℝ≥0 := ⟨n,hn.le⟩
  have hN : N ≠ 0 := (show 0 < N from hn).ne'
  have optS := ((proposition_d_3 t ht i j hi hj' H hH).1 N).mpr rfl
  refine lt_of_le_of_lt (iInf_le _ N) (lt_of_lt_of_le ?_ (le_iInf optS))
  simp only [cost42,err42,if_neg hN,h,sub_self,zero_mul,add_zero,rates,← EReal.coe_add,EReal.coe_lt_coe_iff]
  change 2*t.sigt^2*t.d/(n+2*t.sigt^2/t.zeta)+i*n*H < 2*t.sigt^2*t.d/n+j*n*H
  exact add_lt_add (div_lt_div_of_pos_left (by positivity) hn (by simp; positivity))
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hj hn) hH)

private lemma noNoise (t : UserType) (hrd : t.r ≤ t.d) (htau : 0 < t.tau) {i j p : ℝ}
    (hi : 0 < i) (hj : i < j) (hp : 0 < p) {R : ℝ≥0} (he : IsEqCong (t.setSigt 0) i j p R) :
    (R : ℝ) = 0 := by
  have hj' := hi.trans hj
  have h := homBounds he le_rfl (le_refl 0) (by
    rintro ⟨a,n⟩ ho
    have h := ho (.SFT,0)
    have hn := n.2
    have ht := mul_nonneg (sub_nonneg.mpr hrd) htau.le
    have hH : 0 < p+(R:ℝ)^2 := by positivity
    have hv : 0 ≤ rates i j a * (n:ℝ) := mul_nonneg (by cases a; exact hi.le; exact hj'.le) hn
    refine ⟨hv, le_of_not_gt fun hpos => ?_⟩
    have hc := mul_pos hpos hH
    cases a <;> simp only [demand,cost42,err42,rates,show (t.setSigt 0).sigt = 0 from rfl,
      show (t.setSigt 0).d = t.d from rfl, show (t.setSigt 0).r = t.r from rfl,
      show (t.setSigt 0).tau = t.tau from rfl, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,
      zero_mul, zero_div, zero_add, lt_self_iff_false, if_false, NNReal.coe_zero,
      EReal.coe_zero, add_zero, ite_self, ← EReal.coe_add, EReal.coe_nonpos] at h hc <;> linarith)
  exact le_antisymm h.2 R.2

theorem solution (t : UserType) (hd : 0 < t.d) (hr : 0 ≤ t.r) (hrd : t.r ≤ t.d)
    (hsb : 0 ≤ t.sigbar) (hm : 0 < t.m) (hpi : 0 < t.piv) (htau : 0 < t.tau) (RI RS p : ℝ)
    (hRI : 0 < RI) (hRS : RI < RS) (hp : 0 < p) :
    ∃ s1 s2 : ℝ, 0 < s1 ∧ s1 ≤ s2 ∧
      EqIncreasingOn (fun x R => IsEqCong (t.setSigt x) RI RS p R) (Icc 0 s1) ∧
      EqDecreasingOn (fun x R => IsEqCong (t.setSigt x) RI RS p R) (Ici s2) := by
  have hj := hRI.trans hRS
  have hz : 0 < t.zeta := by unfold UserType.zeta; positivity
  have feasible (x : ℝ) (hx : 0 < x) : IsFeasibleType (t.setSigt x) :=
    ⟨hd, hr, hrd, hsb, hx, hm, hpi, htau⟩
  let M := p + 2*t.d*RS/p
  let K := Real.sqrt (2*t.d*RS*M)
  let L := Real.sqrt (2*t.d*RI/M)
  let C := 2*RI/t.zeta
  let A := (t.d-t.r)*t.tau
  have hM : 0 < M := by unfold M; positivity
  have hK : 0 < K := by unfold K; positivity
  have hL : 0 < L := by unfold L; positivity
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hrd) htau.le
  let δ := if A = 0 then 1 else A/(4*K)
  have hδ : 0 < δ := by unfold δ; split_ifs with h; norm_num; exact div_pos (lt_of_le_of_ne hA (Ne.symm h)) (by positivity)
  let u := min (min 1 δ) (L/(2*C))
  have hu : 0 < u := by unfold u; positivity
  let B := Real.sqrt (2*t.d*RS*p)
  have hB : 0 < B := by unfold B; positivity
  let v := max (max u 1) (max ((A+t.r*t.zeta+1)/B) (t.r*t.zeta^2/(2*RI*p)))
  have huv : u ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have low (x : ℝ) (hx : 0 < x) (hxu : x ≤ u) (R : ℝ≥0) (he : IsEqCong (t.setSigt x) RI RS p R) :
      let H := p+(R:ℝ)^2
      H ≤ M ∧ (if t.r = t.d then (R:ℝ) = max 0 (x*Real.sqrt (2*t.d*RI/H) - C*x^2)
        else (R:ℝ) = x*Real.sqrt (2*t.d*RS/H)) := by
    let H := p+(R:ℝ)^2
    have hpH : p ≤ H := le_add_of_nonneg_right (sq_nonneg _)
    have hH := hp.trans_le hpH
    obtain ⟨hb,_,hs,hi⟩ := homDemand (feasible x hx) hRI hRS hp he
    change (R:ℝ) ≤ Real.sqrt (2*x^2*t.d*RS/H) at hb
    rw [rootFactor _ _ _ _ hx.le] at hb
    have hx1 := (le_min_iff.mp (le_min_iff.mp hxu).1).1
    have hxδ := (le_min_iff.mp (le_min_iff.mp hxu).1).2
    have hR : (R:ℝ) ≤ Real.sqrt (2*t.d*RS/p) := hb.trans ((mul_le_of_le_one_left (by positivity) hx1).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hp hpH)))
    have hHM : H ≤ M := add_le_add_right ((sq_le_sq₀ R.2 (Real.sqrt_nonneg _)).mpr hR |>.trans_eq
      (Real.sq_sqrt (by positivity))) _
    refine ⟨hHM, ?_⟩
    split_ifs with h
    · have hh := hi (fullCover (feasible x hx) h hRI hRS hH)
      change (R:ℝ) = max 0 (Real.sqrt (2*x^2*t.r*RI/H) - 2*x^2*RI/t.zeta) at hh
      rw [h, rootFactor _ _ _ _ hx.le, show 2*x^2*RI/t.zeta = C*x^2 by unfold C; ring] at hh
      exact hh
    · have hA' : 0 < A := mul_pos (sub_pos.mpr (lt_of_le_of_ne hrd h)) htau
      rw [show δ = A/(4*K) from if_neg hA'.ne', le_div_iff₀ (by positivity)] at hxδ
      have hS : Phi (t.setSigt x) RI RS .SFT H < (A : EReal) := by
        rw [(proposition_d_3 _ (feasible x hx) _ _ hRI hj _ hH).2.2.1, EReal.coe_lt_coe_iff]
        change 2 * Real.sqrt (2*x^2*t.d*RS*H) < A
        rw [show 2*x^2*t.d*RS*H = x^2*(2*t.d*RS*H) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
        have hk : Real.sqrt (2*t.d*RS*H) ≤ K := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHM (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left hk hx.le]
      have hI : (A:EReal) ≤ Phi (t.setSigt x) RI RS .ICL H := by
        apply le_iInf
        intro n
        simp only [cost42, err42, rates, ← EReal.coe_add, EReal.coe_le_coe_iff]
        change A ≤ 2*x^2*t.r/((n:ℝ)+2*x^2/t.zeta)+A+RI*(n:ℝ)*H
        exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      have hh := hs (hS.trans_le hI)
      change (R:ℝ) = Real.sqrt (2*x^2*t.d*RS/H) at hh
      rwa [rootFactor _ _ _ _ hx.le] at hh
  have high (x : ℝ) (hv : v ≤ x) (R : ℝ≥0) (he : IsEqCong (t.setSigt x) RI RS p R) : (R:ℝ) = 0 := by
    have hx := hu.trans_le (huv.trans hv)
    simp only [v, max_le_iff] at hv
    obtain ⟨⟨_,hx1⟩,h1,h2⟩ := hv
    let H := p+(R:ℝ)^2
    have hpH : p ≤ H := le_add_of_nonneg_right (sq_nonneg _)
    have hH := hp.trans_le hpH
    rw [div_le_iff₀ hB] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    have hcut : t.r*t.zeta^2 ≤ 2*x^2*RI*H := by
      nlinarith only [h2, mul_le_mul_of_nonneg_left hpH (show 0 ≤ 2*x^2*RI by positivity),
        mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) (show 0 ≤ 2*RI*p by positivity)]
    obtain ⟨_,_,hS,hI⟩ := proposition_d_3 _ (feasible x hx) _ _ hRI hj _ hH
    have hlt : Phi (t.setSigt x) RI RS .ICL H < Phi (t.setSigt x) RI RS .SFT H := by
      rw [hS,hI,EReal.coe_lt_coe_iff]
      change A+(if t.r*t.zeta^2/(2*x^2) ≤ RI*H then t.r*t.zeta else _) < 2*Real.sqrt (2*x^2*t.d*RS*H)
      rw [if_pos ((div_le_iff₀ (by positivity : 0 < 2*x^2)).mpr (by linarith)),
        show 2*x^2*t.d*RS*H = x^2*(2*t.d*RS*H) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
      have hb : B ≤ Real.sqrt (2*t.d*RS*H) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpH (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left hb hx.le]
    have hh := (homDemand (feasible x hx) hRI hRS hp he).2.2.2 hlt
    change (R:ℝ) = max 0 (Real.sqrt (2*x^2*t.r*RI/H) - 2*x^2*RI/t.zeta) at hh
    rw [hh, max_eq_left_iff, sub_nonpos, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  refine ⟨u,v,hu,huv,?_,?_⟩
  · intro x hx y hy hxy X Y hX hY
    rcases hx.1.eq_or_lt with he|hx'
    · subst x
      exact NNReal.coe_le_coe.mp ((noNoise t hrd htau hRI hRS hp hX).trans_le Y.2)
    have hy' := hx'.trans_le hxy
    obtain ⟨_,ex⟩ := low x hx' hx.2 X hX
    obtain ⟨hm',ey⟩ := low y hy' hy.2 Y hY
    apply NNReal.coe_le_coe.mp
    by_contra! h
    have hH : p + (Y:ℝ)^2 ≤ p + (X:ℝ)^2 := add_le_add_right ((sq_le_sq₀ Y.2 X.2).mpr h.le) p
    have hroot (b : ℝ) (hb : 0 < b) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*t.d*b) (by positivity) hH)
    split_ifs at ex ey with hr'
    · have hL' : L ≤ Real.sqrt (2*t.d*RI/(p+(Y:ℝ)^2)) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hm')
      have hxy' := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (hy.2.trans (min_le_right _ _))
      have hk : C*(x+y) ≤ Real.sqrt (2*t.d*RI/(p+(Y:ℝ)^2)) := by nlinarith
      refine h.not_ge (ex.trans_le ((max_le_max le_rfl ?_).trans_eq ey.symm))
      apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (hroot RI hRI) hx'.le) le_rfl)
      linear_combination mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hxy)
    · exact h.not_ge (ex.trans_le ((mul_le_mul hxy (hroot RS hj) (by positivity) hy'.le).trans_eq ey.symm))
  · intro x hx y hy _ X Y hX hY
    exact NNReal.coe_le_coe.mp ((high y hy Y hY).trans_le X.2)
