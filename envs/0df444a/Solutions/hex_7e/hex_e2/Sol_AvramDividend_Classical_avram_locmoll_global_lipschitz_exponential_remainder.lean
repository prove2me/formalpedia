-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_global_lipschitz_exponential_remainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:47:52.79642+00:00
-- url     : https://prove2.me/submissions/692bc255-29f7-4bf1-9132-22f0bdb32aee

import Mathlib
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Exponential remainders and the logarithmic deficit envelope. -/
theorem solution
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ u v : ℝ, |w u - w v| ≤ L * |u - v|)
    (x : ℝ) :
    ∃ (H G : ℝ → ℝ) (K : ℝ),
      0 ≤ K ∧ ContinuousOn H (Ioi 0) ∧ ContinuousOn G (Ioi 0) ∧
      (∀ u > 0, |H u| ≤ G u) ∧
      (∀ a > 0, ∃ M : ℝ, ∀ u ≥ a, G u ≤ M) ∧
      H 1 = (iteratedDeriv 2 w x - deriv w x)/2 ∧ G 1 = K*(3/2) ∧
      (∀ z : ℝ, w (x+z) = w x + deriv w x*(Real.exp z-1) +
        (Real.exp z-1)^2*H (Real.exp z)) ∧
      (∀ z : ℝ, (Real.exp z-1)^2*G (Real.exp z) =
        K*((Real.exp z-1)^2 + (Real.exp z-1-z))) := by
  classical
  let T (k : ℝ → ℝ) (p : ℝ × ℝ) :=
    if p.2 = 0 then iteratedDeriv 2 k p.1/2 else
      (k (p.1+p.2)-k p.1-deriv k p.1*p.2)/p.2^2
  have hTlag (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (x v : ℝ) (hv : v ≠ 0) :
      ∃ ξ, |ξ-x| ≤ |v| ∧ T k (x,v) = iteratedDeriv 2 k ξ/2 := by
    have hne : x ≠ x+v := by intro h; apply hv; linarith
    have hks : ContDiffOn ℝ (1+1) k (uIcc x (x+v)) := by
      simpa only [one_add_one_eq_two] using hk.contDiffOn
    obtain ⟨ξ,hξ,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hks
    have hd := ((hk.differentiable (by norm_num)) x).derivWithin
      (uniqueDiffOn_uIcc hne x left_mem_uIcc)
    norm_num [taylorWithinEval_succ,iteratedDerivWithin_one,hd,smul_eq_mul] at he
    refine ⟨ξ,?_,?_⟩
    · rw [uIoo,mem_Ioo] at hξ
      rcases le_total x (x+v) with h | h
      · rw [min_eq_left h,max_eq_right h] at hξ
        rw [abs_of_nonneg (by linarith : 0 ≤ ξ-x),abs_of_nonneg (by linarith : 0 ≤ v)]
        linarith
      · rw [min_eq_right h,max_eq_left h] at hξ
        rw [abs_of_nonpos (by linarith : ξ-x ≤ 0),abs_of_nonpos (by linarith : v ≤ 0)]
        linarith
    · simp only [T,if_neg hv]
      apply (div_eq_iff (pow_ne_zero 2 hv)).2
      convert he using 1 <;> ring
  have hTc (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) : Continuous (T k) := by
    have hk2 := ContDiff.continuous_iteratedDeriv 2 hk (by norm_num)
    have hk1 := hk.continuous_deriv (by norm_num)
    rw [continuous_iff_continuousAt]
    rintro ⟨x,v⟩
    by_cases hv : v = 0
    · subst v
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨d,hd,hdp⟩ := Metric.continuousAt_iff.mp
        (hk2.div_const 2).continuousAt ε hε
      refine ⟨d/3,by positivity,?_⟩
      rintro ⟨y,w⟩ hdist
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero] at hdist
      simp only [T,if_pos rfl]
      by_cases hw : w = 0
      · subst w
        simpa [T] using hdp (show dist y x < d by rw [Real.dist_eq]; linarith [hdist.1])
      · obtain ⟨ξ,hξ,he⟩ := hTlag k hk y w hw
        have hξx : dist ξ x < d := by
          rw [Real.dist_eq]
          calc
            |ξ-x| ≤ |ξ-y|+|y-x| := by
              rw [show ξ-x = (ξ-y)+(y-x) by ring]
              exact abs_add_le _ _
            _ < d := by linarith [hdist.1,hdist.2]
        have hh := hdp hξx
        change dist (T k (y,w)) (iteratedDeriv 2 k x/2) < ε
        rw [he]
        exact hh
    · have hc : ContinuousAt (fun p : ℝ×ℝ =>
          (k (p.1+p.2)-k p.1-deriv k p.1*p.2)/p.2^2) (x,v) := by
        apply ContinuousAt.div
        · exact ((hk.continuous.comp (continuous_fst.add continuous_snd)).sub
            (hk.continuous.comp continuous_fst) |>.sub
              ((hk1.comp continuous_fst).mul continuous_snd)).continuousAt
        · exact (continuous_snd.pow 2).continuousAt
        · exact pow_ne_zero 2 hv
      apply hc.congr
      filter_upwards [(continuous_snd.continuousAt (x := (x,v))).eventually_ne hv] with p hp
      simp [T,hp]
  have hTid (k : ℝ → ℝ) (y v : ℝ) :
      k (y+v) = k y+deriv k y*v+v^2*T k (y,v) := by
    by_cases hv : v=0
    · simp [hv]
    · simp [T,hv]
      field_simp
      <;> ring

  let J (g : ℝ → ℝ) (y u : ℝ) := if u=1 then
    (iteratedDeriv 2 g y-deriv g y)/2 else
    (g (y+Real.log u)-g y-deriv g y*(u-1))/(u-1)^2
  have hJ (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (y : ℝ) :
      ContinuousOn (J g y) (Ioi 0) := by
    have hgT := hTc g hg
    have heT := hTc Real.exp Real.contDiff_exp
    intro u hu
    have hu0 : 0 < u := hu
    apply ContinuousAt.continuousWithinAt
    by_cases h : u=1
    · let Q (r : ℝ) :=
        (T g (y,Real.log r)-deriv g y*T Real.exp (0,Real.log r)) /
          (1+Real.log r*T Real.exp (0,Real.log r))^2
      have hlc : ContinuousAt Real.log u := Real.continuousAt_log hu0.ne'
      have hgq : ContinuousAt (fun r : ℝ => T g (y,Real.log r)) u :=
        hgT.continuousAt.comp' ((continuousAt_const :
          ContinuousAt (fun _ : ℝ => y) u).prodMk hlc)
      have heq : ContinuousAt (fun r : ℝ => T Real.exp (0,Real.log r)) u :=
        heT.continuousAt.comp' ((continuousAt_const :
          ContinuousAt (fun _ : ℝ => (0:ℝ)) u).prodMk hlc)
      have hQ : ContinuousAt Q u := by
        apply (hgq.sub (heq.const_mul (deriv g y))).div
          ((continuousAt_const.add (hlc.mul heq)).pow 2)
        simp [h]
      apply hQ.congr
      filter_upwards [lt_mem_nhds hu0] with r hr
      by_cases hr1 : r=1
      · have hExp2 : iteratedDeriv 2 Real.exp 0 = 1 := by
          simpa using congrFun (iteratedDeriv_exp_const_mul 2 (1:ℝ)) (0:ℝ)
        simp [Q,J,T,hr1,hExp2]
        ring
      · have hv : Real.log r ≠ 0 := by
          intro hv; apply hr1; rw [← Real.exp_log hr,hv,Real.exp_zero]
        have he := hTid Real.exp 0 (Real.log r)
        simp only [zero_add,Real.exp_log hr,Real.exp_zero,Real.deriv_exp] at he
        have he' : r-1 = Real.log r*(1+Real.log r*T Real.exp (0,Real.log r)) := by
          linarith [he]
        have hn : 1+Real.log r*T Real.exp (0,Real.log r) ≠ 0 := by
          intro hn; apply hr1; rw [hn,mul_zero,sub_eq_zero] at he'; exact he'
        have hg' := hTid g y (Real.log r)
        simp only [Q,J,if_neg hr1]
        rw [he',hg']
        field_simp
        <;> ring
    · have hc : ContinuousAt (fun r : ℝ =>
          (g (y+Real.log r)-g y-deriv g y*(r-1))/(r-1)^2) u := by
        apply ContinuousAt.div
        · exact (((hg.continuous.continuousAt.comp'
            (continuousAt_const.add (Real.continuousAt_log hu0.ne'))).sub
            continuousAt_const).sub
            ((continuousAt_id.sub continuousAt_const).const_mul _))
        · exact (continuousAt_id.sub continuousAt_const).pow 2
        · exact pow_ne_zero 2 (sub_ne_zero.mpr h)
      apply hc.congr
      filter_upwards [continuousAt_id.eventually_ne h] with r hr
      have hr' : r ≠ 1 := hr
      simp [J,hr']
  have hJid (g : ℝ → ℝ) (y z : ℝ) :
      g (y+z) = g y + deriv g y*(Real.exp z-1) +
        (Real.exp z-1)^2*J g y (Real.exp z) := by
    by_cases hz : z=0
    · simp [hz,J]
    · have he : Real.exp z ≠ 1 := by
        intro he; apply hz; exact Real.exp_injective (by simpa using he)
      simp only [J,if_neg he,Real.log_exp]
      field_simp
      <;> ring
  let H := J w x
  let D : ℝ → ℝ := fun u => -J id 0 u
  have hH := hJ w hw x
  have hD : ContinuousOn D (Ioi 0) := (hJ id contDiff_id 0).neg
  have hD1 : D 1 = 1/2 := by
    norm_num [D,J,iteratedDeriv_succ]
  have hDef (u : ℝ) (hu : u ≠ 1) :
      D u = (u-1-Real.log u)/(u-1)^2 := by
    simp [D,J,hu]
    ring
  have hDnon (u : ℝ) (hu : 0 < u) : 0 ≤ D u := by
    by_cases he : u=1
    · rw [he,hD1]; norm_num
    · rw [hDef u he]
      exact div_nonneg (by linarith [Real.log_le_sub_one_of_pos hu]) (sq_nonneg _)
  have hDexp (z : ℝ) : (Real.exp z-1)^2*D (Real.exp z) =
      Real.exp z-1-z := by
    have hh := hJid id 0 z
    simp only [id_eq,zero_add,deriv_id,zero_add,one_mul] at hh
    dsimp [D]
    linarith [hh]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hH.mono (show Icc (1/2 : ℝ) 2 ⊆ Ioi 0 from fun u hu => by
      exact lt_of_lt_of_le (by norm_num) hu.1))
  let K := |B|+3*L+2*|deriv w x|+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let G (u : ℝ) := K*(1+D u)
  refine ⟨H,G,K,hK,hH, (continuousOn_const.add hD).const_mul K,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    have hd := hDnon u hu
    by_cases hi : u ∈ Icc (1/2 : ℝ) 2
    · have hb : |H u| ≤ B := by simpa only [Real.norm_eq_abs] using hB u hi
      have hbK : B ≤ K := by dsimp [K]; linarith [le_abs_self B,abs_nonneg (deriv w x)]
      change |H u| ≤ K*(1+D u)
      nlinarith [mul_nonneg hK hd]
    · have hfar : 1/2 ≤ |u-1| := by
        by_cases hh : u < 1/2
        · rw [abs_of_neg (by linarith : u-1<0)]; linarith
        · have hbig : 2 < u := lt_of_not_ge (fun h => hi ⟨le_of_not_gt hh,h⟩)
          rw [abs_of_pos (by linarith : 0<u-1)]; linarith
      have hne : u ≠ 1 := by intro h; subst u; norm_num at hfar
      have hsq : 0 < (u-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hlin : |u-1| ≤ 2*(u-1)^2 := by
        nlinarith [sq_abs (u-1),mul_nonneg (abs_nonneg (u-1)) (show 0 ≤ 2*|u-1|-1 by linarith)]
      have hDefEq : (u-1)^2*D u = u-1-Real.log u := by
        rw [hDef u hne]
        field_simp
      have hlog : |Real.log u| ≤ (u-1)^2*D u+|u-1| := by
        rw [hDefEq]
        have hh := abs_add_le (Real.log u-(u-1)) (u-1)
        rw [show Real.log u-(u-1)+(u-1)=Real.log u by ring,
          abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hu] :
            Real.log u-(u-1)≤0)] at hh
        linarith
      have hwLip := hLip (x+Real.log u) x
      rw [show x+Real.log u-x=Real.log u by ring] at hwLip
      change |J w x u| ≤ K*(1+D u)
      rw [show J w x u = (w (x+Real.log u)-w x-deriv w x*(u-1))/(u-1)^2
        by simp [J,hne],abs_div,abs_of_nonneg hsq.le]
      apply (div_le_iff₀ hsq).2
      have hn : |w (x+Real.log u)-w x-deriv w x*(u-1)| ≤
          L*|Real.log u|+|deriv w x| *|u-1| := by
        calc
          _ ≤ |w (x+Real.log u)-w x|+|deriv w x*(u-1)| := by
            simpa only [sub_eq_add_neg,abs_neg] using
              abs_add_le (w (x+Real.log u)-w x) (-(deriv w x*(u-1)))
          _ ≤ _ := by rw [abs_mul]; exact add_le_add hwLip le_rfl
      have hL' := mul_le_mul_of_nonneg_left hlog hL
      have ht := mul_le_mul_of_nonneg_left hlin (add_nonneg hL (abs_nonneg (deriv w x)))
      have hK' : 2*(L+|deriv w x|) ≤ K := by dsimp [K]; linarith [abs_nonneg B]
      have hKL : L ≤ K := by dsimp [K]; linarith [abs_nonneg B,abs_nonneg (deriv w x)]
      have ha := mul_le_mul_of_nonneg_right hK' hsq.le
      have hb := mul_le_mul_of_nonneg_right hKL (mul_nonneg hsq.le hd)
      nlinarith [hn,hL',ht,ha,hb]
  · intro a ha
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD.mono (show Icc a (max a 2) ⊆ Ioi 0 from fun u hu => ha.trans_le hu.1))
    refine ⟨K*(1+|M|+1),?_⟩
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu
    have hd : D u ≤ |M|+1 := by
      by_cases hi : u ≤ max a 2
      · have hb := hM u ⟨hu,hi⟩
        rw [Real.norm_eq_abs] at hb
        linarith [le_abs_self (D u),le_abs_self M]
      · have hbig : 2 < u := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hi)
        have hne : u ≠ 1 := by linarith
        rw [hDef u hne]
        apply (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).2
        have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        have hh : u-1 ≤ (u-1)^2 := by nlinarith
        have hp := mul_nonneg (abs_nonneg M) (sq_nonneg (u-1))
        nlinarith
    change K*(1+D u) ≤ _
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  · simp [H,J]
  · change K*(1+D 1) = K*(3/2)
    rw [hD1]
    ring
  · exact hJid w x
  · intro z
    dsimp [G]
    rw [show (Real.exp z-1)^2*(K*(1+D (Real.exp z))) =
      K*((Real.exp z-1)^2+(Real.exp z-1)^2*D (Real.exp z)) by ring,hDexp]
