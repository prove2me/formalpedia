-- Prove2me | solution 1 for SuspensionContract.ControlBand.lemma_EC_12
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:49.860035+00:00
-- url     : https://prove2.me/submissions/22f5bc01-3743-4544-975c-8d861f21f160

import Mathlib
import Definitions.hex_44.hex_bc.Def_SuspensionContract_ControlBand_Thresholds
import Definitions.hex_2d.hex_62.Def_SuspensionContract_ControlBand_Construction

open SuspensionContract.ControlBand Set Filter Topology

noncomputable section

private def U (k : ℝ) (d : ℝ → ℝ) (x : ℝ) := x ^ k * (d x - 1)

private def NoRise (k : ℝ) (d : ℝ → ℝ) (T : ℝ) :=
  ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < T → U k d b < U k d a →
    AntitoneOn (U k d) (Icc b T)

private structure Raw (P : Params) (T : ℝ) (f d : ℝ → ℝ) : Prop where
  st : P.Standing
  top : T < P.wbar
  df : ∀ x, 0 < x → HasDerivAt f (d x) x
  cd : ∀ x, 0 < x → ContinuousAt d x
  flat : ∀ x, T ≤ x → f x = f T
  zero : ∀ x, T ≤ x → d x = 0
  eqn : ∀ x, 0 < x → x ≤ T →
    (P.μ + P.r) * f x - P.μ * f (x + P.β) + P.ρ * (P.wbar - x) * d x
      - (P.μ * P.R - P.c) + (P.ρ - P.r) * x = 0

variable {P : Params} {T : ℝ} {f d : ℝ → ℝ}

private lemma rho_pos (hP : P.Standing) : 0 < P.ρ := hP.2.2.2.1.1.trans_le hP.2.2.2.1.2

private lemma mu_pos (hP : P.Standing) : 0 < P.μ := hP.1.1.trans_lt hP.1.2

private lemma beta_pos (hP : P.Standing) : 0 < P.β :=
  div_pos hP.2.1.1 (sub_pos.mpr hP.1.2)

private lemma raw_of_solves (hP : P.Standing) (ht : 0 < T) (hw : T < P.wbar)
    (h : P.SolvesDDE T f) : Raw P T f (deriv f) := by
  let g := derivWithin f (Icc 0 T)
  have flat : ∀ x, T ≤ x → f x = f T := fun x hx =>
    (h.2.2 x hx).trans (h.2.2 T le_rfl).symm
  have gt : g T = 0 := by
    have he := h.2.1 T ⟨ht.le, le_rfl⟩
    rw [min_eq_right (le_add_of_nonneg_right (beta_pos hP).le), h.2.2 T le_rfl] at he
    have hv : P.r * P.VbarFn T = P.R * P.μ - P.c - (P.ρ - P.r) * T :=
      mul_div_cancel₀ _ hP.2.2.2.1.1.ne'
    apply (mul_eq_zero.mp (show P.ρ * (P.wbar - T) * g T = 0 by
      dsimp [g]; linarith only [he, hv])).resolve_left
    exact (mul_pos (rho_pos hP) (sub_pos.mpr hw)).ne'
  have dg : ∀ x, 0 < x → x ≤ T → HasDerivAt f (g x) x := by
    intro x hx hxT
    have hd := (h.1.differentiableOn one_ne_zero x ⟨hx.le, hxT⟩).hasDerivWithinAt
    rcases hxT.eq_or_lt with rfl | hlt
    · rw [gt, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
      refine HasDerivWithinAt.union ?_ ((hasDerivAt_const x (f x)).hasDerivWithinAt.congr
        (fun y hy => flat y hy) rfl)
      rw [← gt]
      exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hx)
    exact hd.hasDerivAt (Icc_mem_nhds hx hlt)
  have dz : ∀ x, T ≤ x → deriv f x = 0 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hlt
    · exact (dg _ ht le_rfl).deriv.trans gt
    apply HasDerivAt.deriv
    apply (hasDerivAt_const x (f T)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hlt] with y hy using flat y (le_of_lt hy)
  refine ⟨hP, hw, ?_, ?_, flat, dz, ?_⟩
  · intro x hx
    rcases le_total x T with hle | hle
    · rw [(dg x hx hle).deriv]; exact dg x hx hle
    rw [dz x hle]
    rcases hle.eq_or_lt with rfl | hlt
    · rw [← gt]; exact dg _ hx le_rfl
    apply (hasDerivAt_const x (f T)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hlt] with y hy using flat y (le_of_lt hy)
  · intro x hx
    have cg : ContinuousOn g (Icc 0 T) :=
      h.1.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
    have cg' : ContinuousOn (deriv f) (Ioc 0 T) :=
      (cg.mono Ioc_subset_Icc_self).congr (fun y hy => (dg y hy.1 hy.2).deriv)
    rcases lt_trichotomy x T with hlt | rfl | hgt
    · exact cg'.continuousAt (Ioc_mem_nhds hx hlt)
    · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := x)]
      exact ((cg' x ⟨hx, le_rfl⟩).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hx)).union
        (continuousWithinAt_const.congr (fun y hy => dz y hy) (dz x le_rfl))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with y hy using dz y (le_of_lt hy)
  · intro x hx hxT
    rw [(dg x hx hxT).deriv]
    have he := h.2.1 x ⟨hx.le, hxT⟩
    rw [show f (min (x + P.β) T) = f (x + P.β) by
      rcases le_total (x + P.β) T with hl | hl
      · rw [min_eq_left hl]
      · rw [min_eq_right hl, flat _ hl]] at he
    exact he

private lemma Raw.dd (h : Raw P T f d) {x : ℝ} (hx : 0 < x) (ht : x < T) :
    HasDerivAt d (deriv d x) x ∧
    P.ρ * (P.wbar - x) * deriv d x =
      (P.ρ - P.r) * (d x - 1) + P.μ * (d (x + P.β) - d x) := by
  let N (y : ℝ) := P.μ * f (y + P.β) - (P.μ + P.r) * f y +
    (P.μ * P.R - P.c) - (P.ρ - P.r) * y
  let D (y : ℝ) := P.ρ * (P.wbar - y)
  have hN : HasDerivAt N (P.μ * (d (x + P.β) * 1) - (P.μ + P.r) * d x -
      (P.ρ - P.r) * 1) x :=
    ((((h.df _ (add_pos hx (beta_pos h.st))).comp x
      ((hasDerivAt_id' x).add_const P.β)).const_mul P.μ |>.sub
      ((h.df x hx).const_mul (P.μ + P.r))).add_const _).sub
      ((hasDerivAt_id' x).const_mul _)
  have hD : HasDerivAt D (P.ρ * (-1)) x :=
    ((hasDerivAt_id' x).const_sub _).const_mul _
  have hn : ∀ y, 0 < y → y < T → D y ≠ 0 :=
    fun y _ hy => (mul_pos (rho_pos h.st) (sub_pos.mpr (hy.trans h.top))).ne'
  have he : (fun y => D y * d y) =ᶠ[𝓝 x] N := by
    filter_upwards [Ioo_mem_nhds hx ht] with y hy
    dsimp [D, N]
    linarith only [h.eqn y hy.1 hy.2.le]
  have hd : DifferentiableAt ℝ d x := by
    apply (hN.div hD (hn x hx ht)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [he, Ioo_mem_nhds hx ht] with y hy hyt
    exact ((div_eq_iff (hn y hyt.1 hyt.2)).2 (hy.symm.trans (mul_comm _ _))).symm
  refine ⟨hd.hasDerivAt, ?_⟩
  have e := (hD.mul hd.hasDerivAt).unique (hN.congr_of_eventuallyEq he)
  dsimp [D] at e
  linarith only [e]

-- Maximum principle for an affine comparison.  Maximize a forward increment
-- rather than the value, so that the shift in the equation is harmless.
private lemma Raw.barrier (h : Raw P T f d) {x m : ℝ} (hx : 0 < x) (ht : x < T)
    (hm : 0 ≤ m) (hq : (P.ρ - P.r) * (m - 1) ≤ 0) (hd : d x ≤ m) :
    AntitoneOn (fun y => f y - m * y) (Icc x T) := by
  let J (y : ℝ) := f y - m * y
  let S := (Icc x T ×ˢ Icc x T) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)
  have hj : ∀ y, 0 < y → HasDerivAt J (d y - m * 1) y :=
    fun y hy => (h.df y hy).sub ((hasDerivAt_id' y).const_mul m)
  have cj : ContinuousOn J (Icc x T) :=
    fun y hy => (hj y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
  have cc : ContinuousOn (fun p : ℝ × ℝ => J p.2 - J p.1) S :=
    (cj.comp continuous_snd.continuousOn (fun _ hp => hp.1.2)).sub
      (cj.comp continuous_fst.continuousOn (fun _ hp => hp.1.1))
  obtain ⟨⟨a,b⟩, ⟨⟨ha,hb⟩,hab⟩, hmax⟩ := hs.exists_isMaxOn
    ⟨(x,x), ⟨left_mem_Icc.mpr ht.le, left_mem_Icc.mpr ht.le⟩, show x ≤ x from le_rfl⟩ cc
  change a ∈ Icc x T at ha
  change b ∈ Icc x T at hb
  change a ≤ b at hab
  have mx : ∀ u v, u ∈ Icc x T → v ∈ Icc x T → u ≤ v → J v - J u ≤ J b - J a :=
    fun u v hu hv huv => hmax (a := (u,v)) ⟨⟨hu,hv⟩,huv⟩
  intro u hu v hv huv
  change J v ≤ J u
  apply sub_nonpos.mp
  apply (mx u v hu hv huv).trans
  by_contra! hp
  have alt : a < b := hab.lt_of_ne (by rintro rfl; simp at hp)
  have ha0 := hx.trans_le ha.1
  have hb0 := hx.trans_le hb.1
  have da : d a ≤ m := by
    rcases ha.1.eq_or_lt with e | e
    · rwa [← e]
    have mi : IsMinOn J (Icc x b) a := by
      intro z hz
      exact (sub_le_sub_iff_left _).mp (mx z b ⟨hz.1,hz.2.trans hb.2⟩ hb hz.2)
    linarith only [(mi.isLocalMin (Icc_mem_nhds e alt)).hasDerivAt_eq_zero (hj a ha0)]
  have db : m ≤ d b := by
    apply sub_nonneg.mp
    have jl := hj b hb0
    rw [mul_one] at jl
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp jl).1
    filter_upwards [Ioo_mem_nhdsLT alt] with z hz
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr ((sub_le_sub_iff_right _).mp
        (mx a z ha ⟨ha.1.trans hz.1.le,hz.2.le.trans hb.2⟩ hz.1.le)))
      (sub_nonpos.mpr hz.2.le)
  have bs := beta_pos h.st
  have shift : J (b + P.β) - J (a + P.β) ≤ J b - J a := by
    have hle := add_le_add_left hab P.β
    rcases le_total (a + P.β) T with h1 | h1
    · have h2 : a + P.β ∈ Icc x T := ⟨ha.1.trans (le_add_of_nonneg_right bs.le), h1⟩
      rcases le_total (b + P.β) T with h3 | h3
      · exact mx _ _ h2 ⟨hb.1.trans (le_add_of_nonneg_right bs.le), h3⟩ hle
      apply le_trans _ (mx _ T h2 (right_mem_Icc.mpr ht.le) h1)
      apply (sub_le_sub_iff_right _).2
      dsimp [J]
      rw [h.flat _ h3]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left h3 hm) _
    · apply le_trans _ hp.le
      dsimp [J]
      rw [h.flat _ h1, h.flat _ (h1.trans hle)]
      exact sub_nonpos.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hle hm) _)
  have ta := mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (rho_pos h.st) (sub_pos.mpr (ha.2.trans_lt h.top))).le (sub_nonpos.mpr da)
  have tb := mul_nonneg
    (mul_pos (rho_pos h.st) (sub_pos.mpr (hb.2.trans_lt h.top))).le (sub_nonneg.mpr db)
  have tq := mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hab)
  have ts := mul_le_mul_of_nonneg_left shift (mu_pos h.st).le
  have tr := mul_pos h.st.2.2.2.1.1 hp
  dsimp [J] at ts tr
  linarith only [ta, tb, tq, ts, tr, h.eqn a ha0 ha.2, h.eqn b hb0 hb.2]

private lemma Raw.lower (h : Raw P T f d) {x : ℝ} (hx : 0 < x) : 0 ≤ d x := by
  rcases lt_or_ge x T with ht | ht
  swap
  · rw [h.zero _ ht]
  by_contra! hn
  have hm := h.barrier hx ht le_rfl
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.st.2.2.2.1.2) (by norm_num)) hn.le
  simp only [zero_mul, sub_zero] at hm
  let c := P.ρ * (P.wbar - T)
  have hc : 0 < c := mul_pos (rho_pos h.st) (sub_pos.mpr h.top)
  let L := (P.μ + P.r) / c
  have hl : 0 < L := div_pos (add_pos (mu_pos h.st) h.st.2.2.2.1.1) hc
  have hL : L * c = P.μ + P.r := div_mul_cancel₀ _ hc.ne'
  let G (y : ℝ) := Real.exp (L * y) * (f y - f T)
  have dG : ∀ y, 0 < y → HasDerivAt G
      (Real.exp (L*y) * (L*1) * (f y - f T) + Real.exp (L*y) * d y) y :=
    fun y hy => ((hasDerivAt_id' y).const_mul L).exp.mul ((h.df y hy).sub_const (f T))
  have lower : ∀ y, y ∈ Icc x T → 0 ≤ d y + L * (f y - f T) := by
    intro y hy
    have y0 := hx.trans_le hy.1
    have hb : f T ≤ f (y + P.β) := by
      rcases le_total (y + P.β) T with h1 | h1
      · exact hm ⟨hy.1.trans (le_add_of_nonneg_right (beta_pos h.st).le),h1⟩
          (right_mem_Icc.mpr ht.le) h1
      rw [h.flat _ h1]
    have he := h.eqn T (hx.trans ht) le_rfl
    rw [h.flat _ (le_add_of_nonneg_right (beta_pos h.st).le), h.zero _ le_rfl] at he
    have hf := hm hy (right_mem_Icc.mpr ht.le) hy.2
    have h1 : c ≤ P.ρ * (P.wbar - y) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hy.2 _) (rho_pos h.st).le
    apply nonneg_of_mul_nonneg_right _ (hc.trans_le h1)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hl.le (sub_nonneg.mpr hf))
    dsimp [c] at h2 hL
    linarith only [h2, congrArg (fun z => z * (f y - f T)) hL, he, h.eqn y y0 hy.2,
      mul_le_mul_of_nonneg_left hb (mu_pos h.st).le,
      mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr h.st.2.2.2.1.2)]
  have mg : MonotoneOn G (Icc x T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x T)
    · exact fun y hy => (dG y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
    · exact fun y hy => (dG y (hx.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt
    intro y hy
    have hy' := interior_subset hy
    rw [(dG y (hx.trans_le hy'.1)).deriv]
    linarith only [mul_nonneg (Real.exp_pos (L*y)).le (lower y hy')]
  have ge := mg (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  simp only [G, sub_self, mul_zero] at ge
  have fx := nonpos_of_mul_nonpos_right ge (Real.exp_pos _)
  exact (not_lt.mpr (lower x (left_mem_Icc.mpr ht.le)))
    (add_neg_of_neg_of_nonpos hn (mul_nonpos_of_nonneg_of_nonpos hl.le fx))

private lemma Raw.fall (h : Raw P T f d) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hd : d x ≤ 1 ∨ P.ρ = P.r) : d y ≤ d x := by
  rcases lt_or_ge y T with ht | ht
  swap
  · rw [h.zero y ht]; exact h.lower hx
  have hq : (P.ρ - P.r) * (d x - 1) ≤ 0 := by
    rcases hd with hd | hd
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.st.2.2.2.1.2) (sub_nonpos.mpr hd)
    simp [hd]
  have hm := h.barrier hx (hxy.trans_lt ht) (h.lower hx) hq le_rfl
  have he := ((h.df y (hx.trans_le hxy)).sub ((hasDerivAt_id' y).const_mul (d x)))
    |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hxy.trans_lt ht) y ⟨hxy,ht.le⟩)
  have he' := hm.derivWithin_nonpos (x := y)
  change derivWithin (fun z => f z - d x * z) _ _ = _ at he
  rw [he, mul_one] at he'
  exact sub_nonpos.mp he'

private def ratio (k b x : ℝ) := (1 + b / x) ^ k * (1 - k * (b / x))

private lemma ratio_lt {k b x : ℝ} (hk : 0 < k) (hk' : k < 1) (hb : 0 < b) (hx : 0 < x) :
    ratio k b x < 1 := by
  have hz := div_pos hb hx
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ b / x by linarith) hk.le hk'.le
  unfold ratio
  rcases le_total 0 (1 - k * (b/x)) with hl | hl
  · nlinarith only [mul_le_mul_of_nonneg_right h hl, sq_pos_of_pos (mul_pos hk hz)]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos
    (show 0 < 1 + b / x by linarith) k).le hl) zero_lt_one

private lemma ratio_deriv {k b x : ℝ} (hk : 0 < k) (hb : 0 < b) (hx : 0 < x) :
    ∃ v, 0 < v ∧ HasDerivAt (ratio k b) v x := by
  let z := b / x
  have hz : 0 < z := div_pos hb hx
  have hp : 0 < 1 + z := by linarith
  have hd : HasDerivAt (fun y => b / y) (-(b / x^2)) x := by
    have he := (hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne'
    simpa [neg_div] using! he
  refine ⟨(b / x^2) * k * (1 + z) ^ (k-1) * ((1+k)*z), by positivity, ?_⟩
  have hd' := ((hd.const_add 1).rpow_const (p := k) (Or.inl hp.ne')).mul
    ((hd.const_mul k).const_sub 1)
  change HasDerivAt (ratio k b) _ x at hd'
  convert hd' using 1
  change _ = -(b / x ^ 2) * k * (1 + z) ^ (k - 1) * (1 - k * z) +
    (1 + z) ^ k * -(k * -(b / x^2))
  rw [Real.rpow_sub_one hp.ne']
  field_simp
  ring

private def B (k b : ℝ) (d : ℝ → ℝ) (x : ℝ) :=
  U k d (x + b) - ratio k b x * U k d x

private lemma U_cont {x k : ℝ} (hx : 0 < x) (hd : ContinuousAt d x) :
    ContinuousAt (U k d) x :=
  (continuousAt_id.rpow_const (Or.inl hx.ne')).mul (hd.sub continuousAt_const)

private lemma B_formula {x k b : ℝ} (d : ℝ → ℝ) (hx : 0 < x) (hb : 0 < b) :
    B k b d x = (x+b)^k / x *
      (x * (d (x+b) - d x) + k * b * (d x - 1)) := by
  unfold B U ratio
  rw [show 1 + b/x = (x+b)/x by field_simp, Real.div_rpow (add_pos hx hb).le hx.le]
  have hk := Real.rpow_pos_of_pos hx k
  field_simp
  ring

private lemma Raw.uDerivative (h : Raw P T f d) {x k : ℝ} (hx : 0 < x) (ht : x < T)
    (hk : k = 1 - P.r / P.ρ) :
    ∃ c, 0 < c ∧ HasDerivAt (U k d) (c * B k P.β d x) x := by
  have hp := rho_pos h.st
  have hb := beta_pos h.st
  have hm := mu_pos h.st
  have hw := sub_pos.mpr (ht.trans h.top)
  have hxk := Real.rpow_pos_of_pos hx k
  have hbk := Real.rpow_pos_of_pos (add_pos hx hb) k
  have hd := h.dd hx ht
  have hd' := ((hasDerivAt_id' x).rpow_const (p := k) (Or.inl hx.ne')).mul
    (hd.1.sub_const 1)
  refine ⟨x^k * P.μ / (P.ρ * (P.wbar-x) * (x + P.β)^k), by positivity, ?_⟩
  change HasDerivAt (U k d) _ x at hd'
  convert hd' using 1
  rw [B_formula d hx hb, Real.rpow_sub_one hx.ne']
  have he : P.ρ * k = P.ρ - P.r := by rw [hk]; field_simp
  have hw' : P.ρ * P.wbar = P.β * P.μ := mul_div_cancel₀ _ hp.ne'
  field_simp
  linear_combination -x * hd.2 + x * (d x - 1) * he - k * (d x - 1) * hw'

private lemma Raw.tail (h : Raw P T f d) {k y : ℝ} (hk : k = 1 - P.r / P.ρ)
    (hk0 : 0 < k) (hy : 0 < y) (hyT : y ≤ T)
    (last : ∀ z, y < z → z ≤ T → B k P.β d z < 0) :
    AntitoneOn (U k d) (Ici y) := by
  have ma : AntitoneOn (U k d) (Icc y T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc y T)
    · intro z hz
      have zp := hy.trans_le hz.1
      exact (U_cont zp (h.cd z zp)).continuousWithinAt
    · rw [interior_Icc]
      intro z hz
      obtain ⟨_,_,hz'⟩ := h.uDerivative (hy.trans hz.1) hz.2 hk
      exact hz'.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz
    obtain ⟨c,hc,hz'⟩ := h.uDerivative (hy.trans hz.1) hz.2 hk
    rw [hz'.deriv]
    exact (mul_neg_of_pos_of_neg hc (last z hz.1 hz.2.le)).le
  have mb : AntitoneOn (U k d) (Ici T) := by
    intro u hu v hv huv
    dsimp [U]
    rw [h.zero _ hu, h.zero _ hv]
    simp only [zero_sub, mul_neg, mul_one, neg_le_neg_iff]
    exact Real.rpow_le_rpow ((hy.trans_le hyT).le.trans hu) huv hk0.le
  intro u hu v hv huv
  rcases le_total T u with htu | hut
  · exact mb htu (htu.trans huv) huv
  rcases le_total v T with hvt | htv
  · exact ma ⟨hu,hut⟩ ⟨hv,hvt⟩ huv
  exact (mb (mem_Ici.mpr le_rfl) htv htv).trans (ma ⟨hu,hut⟩ ⟨hyT,le_rfl⟩ hut)

private lemma Raw.last_pos (h : Raw P T f d) {k y : ℝ} (hk : k = 1 - P.r / P.ρ)
    (hk0 : 0 < k) (hy : 0 < y) (hB : 0 ≤ B k P.β d y)
    (last : ∀ z, y < z → z ≤ T → B k P.β d z < 0) : 1 < d y := by
  have hb := beta_pos h.st
  by_contra! hd
  have hd' := h.fall hy (le_add_of_nonneg_right hb.le) (Or.inl hd)
  rw [B_formula d hy hb] at hB
  have he := nonneg_of_mul_nonneg_right hB (div_pos (Real.rpow_pos_of_pos (add_pos hy hb) k) hy)
  have h1 : d y = 1 := by
    apply hd.eq_or_lt.resolve_right
    intro hl
    exact (not_lt.mpr he) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hd'))
      (mul_neg_of_pos_of_neg (mul_pos hk0 hb) (sub_neg.mpr hl)))
  have h2 : d (y + P.β) = 1 := by
    rw [h1, sub_self, mul_zero, add_zero] at he
    exact (hd'.trans hd).antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right he hy))
  have hyb : y + P.β < T := by
    by_contra! hge
    linarith only [h2, h.zero _ hge]
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_add_of_pos_right y hb)
  have eq : d =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hz hz'] with w hw
    have hw1 := (h.fall hy hw.1.le (Or.inl hd)).trans hd
    exact hw1.antisymm (h2.ge.trans (h.fall (hy.trans hw.1) hw.2.le (Or.inl hw1)))
  have hd0 := (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq eq
  have hz0 := hy.trans hz
  have hdu := ((hasDerivAt_id' z).rpow_const (p := k) (Or.inl hz0.ne')).mul
    (hd0.sub_const 1)
  obtain ⟨c,hc,hu⟩ := h.uDerivative hz0 (hz'.trans hyb) hk
  have heq := hu.unique hdu
  rw [eq.self_of_nhds, sub_self, mul_zero, mul_zero, add_zero] at heq
  exact (mul_neg_of_pos_of_neg hc (last _ hz (hz'.trans hyb).le)).ne heq

-- A minimum at s would give U(s+β) = ratio(s) U(s) < U(s).
-- On the final decreasing tail this also forces U to increase just before s.
private lemma Raw.no_min (h : Raw P T f d) {k a s y : ℝ} (hk : k = 1 - P.r / P.ρ)
    (hk0 : 0 < k) (ha : 0 < a) (has : a < s) (hsy : s ≤ y) (hyt : y < T)
    (hpos : 1 < d s) (hmin : IsMinOn (U k d) (Icc a y) s)
    (hzero : B k P.β d s = 0) (tail : AntitoneOn (U k d) (Ici y)) : False := by
  have hs := ha.trans has
  have hb := beta_pos h.st
  have hsp : 0 < U k d s := mul_pos (Real.rpow_pos_of_pos hs k) (sub_pos.mpr hpos)
  have hk1 : k < 1 := hk ▸ by
    exact sub_lt_self _ (div_pos h.st.2.2.2.1.1 (rho_pos h.st))
  have eq := sub_eq_zero.mp hzero
  have hyb : y < s + P.β := by
    by_contra! hle
    have hl := hmin (a := s + P.β) ⟨has.le.trans (le_add_of_nonneg_right hb.le),hle⟩
    exact (not_lt.mpr hl) (eq.trans_lt (mul_lt_of_lt_one_left hsp (ratio_lt hk0 hk1 hb hs)))
  obtain ⟨c,_,hc⟩ := h.uDerivative hs (hsy.trans_lt hyt) hk
  rw [hzero, mul_zero] at hc
  obtain ⟨v,hv,hd⟩ := ratio_deriv hk0 hb hs
  let G := fun z => ratio k P.β z * U k d z
  have dg : HasDerivAt G (v * U k d s) s := by
    simpa using! hd.mul hc
  have inc : ∀ᶠ z in 𝓝[<] s, 0 < B k P.β d z := by
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp dg).1
    filter_upwards [ht.eventually (lt_mem_nhds (mul_pos hv hsp)),
      Ioo_mem_nhdsLT (show y - P.β < s by linarith)] with z hsl hz
    change 0 < slope G s z at hsl
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hz.2), zero_mul] at hsl
    have hlt : G z < G s := sub_neg.mp hsl
    have ht' := tail (show y ≤ z + P.β by linarith [hz.1]) hyb.le
      (add_le_add_left hz.2.le P.β)
    exact sub_pos.mpr (hlt.trans_le (eq.ge.trans ht'))
  obtain ⟨l,hl,hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp inc
  let z := max a l
  have hzs : z < s := max_lt has hl
  have hz0 : 0 < z := ha.trans_le (le_max_left _ _)
  have hcont : ContinuousOn (U k d) (Icc z s) :=
    fun t ht => (U_cont (hz0.trans_le ht.1) (h.cd t (hz0.trans_le ht.1))).continuousWithinAt
  have hm : StrictMonoOn (U k d) (Icc z s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc z s) hcont
    rw [interior_Icc]
    intro t ht
    obtain ⟨u,hu,dt⟩ := h.uDerivative (hz0.trans ht.1) (ht.2.trans (hsy.trans_lt hyt)) hk
    rw [dt.deriv]
    exact mul_pos hu (hl' ⟨lt_of_le_of_lt (le_max_right a l) ht.1, ht.2⟩)
  exact (not_lt.mpr (hmin (a := z) ⟨le_max_left _ _, hzs.le.trans hsy⟩))
    (hm (left_mem_Icc.mpr hzs.le) (right_mem_Icc.mpr hzs.le) hzs)

private lemma Raw.shape (h : Raw P T f d) : NoRise (1 - P.r / P.ρ) d T := by
  intro a b ha hab hbt hdrop
  let k := 1 - P.r / P.ρ
  rcases h.st.2.2.2.1.2.eq_or_lt with e | e
  · intro x hx y hy hxy
    simpa [U, e, div_self (rho_pos h.st).ne'] using
      h.fall ((ha.trans hab).trans_le hx.1) hxy (Or.inr e.symm)
  have hk : 0 < k := sub_pos.mpr ((div_lt_one (rho_pos h.st)).mpr e)
  have cu : ∀ x, 0 < x → ContinuousAt (U k d) x :=
    fun x hx => U_cont hx (h.cd _ hx)
  have cb : ContinuousOn (B k P.β d) (Icc a T) := by
    intro z hz
    have zp := ha.trans_le hz.1
    obtain ⟨_,_,hd⟩ := ratio_deriv hk (beta_pos h.st) zp
    exact ((cu _ (add_pos zp (beta_pos h.st))).comp (f := fun x => x + P.β)
      (continuousAt_id.add_const P.β)
      |>.sub (hd.continuousAt.mul (cu _ zp))).continuousWithinAt
  suffices hn : ∀ z, b < z → z ≤ T → B k P.β d z < 0 from
    (h.tail rfl hk (ha.trans hab) hbt.le hn).mono Icc_subset_Ici_self
  intro z hz hzt
  by_contra! hbz
  have hc := cb.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 0
  obtain ⟨y,hy⟩ := hc.exists_isGreatest ⟨z, ⟨(hab.trans hz).le,hzt⟩,hbz⟩
  have hzy : z ≤ y := hy.2 ⟨⟨(hab.trans hz).le,hzt⟩,hbz⟩
  have hby := hz.trans_le hzy
  have hy0 := (ha.trans hab).trans hby
  have last : ∀ u, y < u → u ≤ T → B k P.β d u < 0 := by
    intro u hu hut
    by_contra! hn
    exact hu.not_ge (hy.2 ⟨⟨((hab.trans hby).trans hu).le,hut⟩,hn⟩)
  have dy := h.last_pos rfl hk hy0 hy.1.2 last
  have hyt : y < T := by
    by_contra! hge
    linarith only [dy, h.zero _ hge]
  have tail := h.tail rfl hk hy0 hyt.le last
  obtain ⟨s,hs,mi⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hab.trans hby).le)
    (show ContinuousOn (U k d) (Icc a y) from
      fun t ht => (cu t (ha.trans_le ht.1)).continuousWithinAt)
  have has : a < s := hs.1.lt_of_ne (by
    rintro rfl; exact hdrop.not_ge (mi ⟨hab.le,hby.le⟩))
  have hs0 := ha.trans has
  have ds : 1 < d s := by
    by_contra! hn
    exact dy.not_ge ((h.fall hs0 hs.2 (Or.inl hn)).trans hn)
  obtain ⟨c,hc',hd⟩ := h.uDerivative hs0 (hs.2.trans_lt hyt) (show k = _ from rfl)
  have he : c * B k P.β d s = 0 := by
    rcases hs.2.eq_or_lt with he | hl
    · have hn : c * B k P.β d s ≤ 0 := by
        apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
        filter_upwards [Ioo_mem_nhdsLT has] with t ht
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (mi ⟨ht.1.le,ht.2.le.trans hs.2⟩))
          (sub_nonpos.mpr ht.2.le)
      exact hn.antisymm (mul_nonneg hc'.le (he ▸ (show 0 ≤ B k P.β d y from hy.1.2)))
    exact (mi.isLocalMin (Icc_mem_nhds has hl)).hasDerivAt_eq_zero hd
  exact h.no_min rfl hk ha has hs.2 hyt ds mi ((mul_eq_zero.mp he).resolve_left hc'.ne') tail

private structure Regular (k T : ℝ) (f d : ℝ → ℝ) : Prop where
  df : ∀ x, 0 < x → HasDerivAt f (d x) x
  cd : ∀ x, 0 < x → ContinuousAt d x
  lower : ∀ x, 0 < x → 0 ≤ d x
  zero : ∀ x, T ≤ x → d x = 0
  fall : ∀ x y, 0 < x → x ≤ y → d x ≤ 1 → d y ≤ d x
  shape : NoRise k d T

private lemma k_nonneg (hP : P.Standing) : 0 ≤ 1 - P.r / P.ρ :=
  sub_nonneg.mpr ((div_le_one (rho_pos hP)).mpr hP.2.2.2.1.2)

private lemma raw_regular (hP : P.Standing) (ht : 0 < T) (hw : T < P.wbar) :
    ∃ d, Regular (1 - P.r / P.ρ) T (P.Vt T) d ∧ ∀ x, T ≤ x → P.Vt T x = P.Vt T T := by
  unfold Params.Vt
  split
  · rename_i hex
    have h := raw_of_solves hP ht hw (Classical.choose_spec hex)
    exact ⟨_, ⟨h.df,h.cd,fun _ => h.lower,h.zero,fun _ _ hx hxy hd =>
      h.fall hx hxy (Or.inl hd),h.shape⟩,h.flat⟩
  refine ⟨fun _ => 0, ⟨fun x _ => hasDerivAt_const x 0, fun _ _ => continuousAt_const,
    fun _ _ => le_rfl,fun _ _ => rfl,fun _ _ _ _ _ => le_rfl,?_⟩,fun _ _ => rfl⟩
  intro a b ha hab _ _ x hx y hy hxy
  simp only [U, zero_sub, mul_neg, mul_one, neg_le_neg_iff]
  exact Real.rpow_le_rpow ((ha.trans hab).le.trans hx.1) hxy (k_nonneg hP)

private lemma d1_eq {x u : ℝ} (hx : 0 < x) (hd : HasDerivAt f u x) : d1 f x = u :=
  hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds hx))

private lemma tangent_shape {k c : ℝ} (hk : 0 ≤ k) (h : Regular k T f d) :
    NoRise k (fun x => d (max c x)) T := by
  intro a b ha hab hbt hdrop
  have hb := ha.trans hab
  have hbm := hb.trans_le (le_max_right c b)
  rcases le_or_gt (d (max c b)) 1 with hl | hl
  · intro x hx y hy hxy
    have hx' := hb.trans_le hx.1
    have hdx := (h.fall _ _ hbm (max_le_max_left c hx.1) hl).trans hl
    have hdy := h.fall _ _ (hx'.trans_le (le_max_right c x)) (max_le_max_left c hxy) hdx
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hdy (le_refl (1 : ℝ)))
      (Real.rpow_pos_of_pos (hx'.trans_le hxy) k).le).trans
      (mul_le_mul_of_nonpos_right (Real.rpow_le_rpow hx'.le hxy hk) (sub_nonpos.mpr hdx))
  have hcb : c < b := by
    by_contra! hle
    dsimp [U] at hdrop
    rw [max_eq_left hle, max_eq_left (hab.le.trans hle)] at hdrop
    rw [max_eq_left hle] at hl
    exact hdrop.not_ge (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le hab.le hk)
      (sub_nonneg.mpr hl.le))
  have hab' : max c a < b := max_lt hcb hab
  have ha' := ha.trans_le (le_max_right c a)
  dsimp [U] at hdrop
  rw [max_eq_right hcb.le] at hdrop hl
  have hda : 1 < d (max c a) := by
    by_contra! hle
    exact hl.not_ge ((h.fall _ _ ha' hab'.le hle).trans hle)
  have hdrop' : U k d b < U k d (max c a) := hdrop.trans_le
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le (le_max_right c a) hk)
      (sub_nonneg.mpr hda.le))
  intro x hx y hy hxy
  dsimp [U]
  rw [max_eq_right (hcb.le.trans hy.1), max_eq_right (hcb.le.trans hx.1)]
  exact h.shape ha' hab' hbt hdrop' hx hy hxy

private lemma cal_regular (hP : P.Standing) (ht : 0 < T) (hw : T < P.wbar) :
    ∃ d, Regular (1 - P.r / P.ρ) T (P.calV T) d := by
  obtain ⟨d,h,hflat⟩ := raw_regular hP ht hw
  let c := P.wcheck T
  let L := fun z => P.Vt T c + d c * (z - c)
  have right : ∀ z, c ≤ z → P.calV T z = P.Vt T z := by
    intro z hz
    rw [Params.calV, if_neg (not_lt.mpr hz)]
    rcases le_total z T with hle | hle
    · rw [min_eq_left hle]
    rw [min_eq_right hle, hflat _ hle]
  have left : ∀ z, 0 < c → z ≤ c → P.calV T z = L z := by
    intro z hc hz
    rcases hz.eq_or_lt with rfl | hh
    · rw [right _ le_rfl]; simp [L]
    rw [Params.calV, if_pos hh, d1_eq hc (h.df c hc)]
  have dl : ∀ x, HasDerivAt L (d c) x := by
    intro x
    simpa [L] using! (((hasDerivAt_id' x).sub_const c).const_mul (d c)).const_add (P.Vt T c)
  refine ⟨fun x => d (max c x), ⟨?_,?_,fun x hx => h.lower _ (hx.trans_le (le_max_right c x)),
    fun x hx => h.zero _ (hx.trans (le_max_right c x)),
    fun x y hx hxy => h.fall _ _ (hx.trans_le (le_max_right c x)) (max_le_max_left c hxy),
    tangent_shape (k_nonneg hP) h⟩⟩
  · intro x hx
    rcases lt_trichotomy x c with hl | he | hr
    · rw [max_eq_left hl.le]
      apply (dl x).congr_of_eventuallyEq
      filter_upwards [Iic_mem_nhds hl] with y hy using left y (hx.trans hl) hy
    · rw [he, max_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
      have hc := hx.trans_eq he
      exact ((dl c).hasDerivWithinAt.congr (fun y hy => left y hc hy) (left c hc le_rfl)).union
        ((h.df c hc).hasDerivWithinAt.congr right (right c le_rfl))
    rw [max_eq_right hr.le]
    apply (h.df x hx).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds hr] with y hy using right y hy
  · intro x hx
    exact (h.cd _ (hx.trans_le (le_max_right c x))).comp (f := fun y => max c y)
      (continuousAt_const.max continuousAt_id)

private lemma breve_nonneg (hP : P.Standing) (hc : P.Condition2) : 0 ≤ P.thetaBreve := by
  have hμ := mu_pos hP
  have hρ := rho_pos hP
  have hr := hP.2.2.2.1.1
  have hb := hP.2.1.1
  have hΔ : 0 < P.Δμ := sub_pos.mpr hP.1.2
  have hq := sub_pos.mpr hc.1
  have he : (P.Rhat * P.Δμ - P.c) * (P.ρ - P.r - P.μ) =
      (P.ρ - P.r) * P.wbar * (P.ρ - P.μ) := by
    unfold Params.Rhat Params.wbar Params.β
    field_simp
    ring
  have hv : P.r * (P.Vbar - P.vlow) = P.R * P.Δμ - P.c - (P.ρ - P.r) * P.wbar := by
    unfold Params.Vbar Params.vlow Params.Δμ
    field_simp
    ring
  unfold Params.thetaBreve
  apply div_nonneg _ (mul_nonneg hμ.le (sub_nonneg.mpr ((one_le_div hr).mpr (by linarith))))
  apply nonneg_of_mul_nonneg_right _ hr
  have hi := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) hΔ.le) hq.le
  linarith only [hi, he, congrArg (fun z => z * (P.ρ - P.r - P.μ)) hv]

private lemma vc_deriv (P : Params) (C : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (P.Vc C) (1 + C * (P.r / P.ρ) * x ^ (P.r / P.ρ - 1)) x := by
  simpa [Params.Vc, mul_assoc] using!
    ((hasDerivAt_id' x).const_add P.vlow).add
      (((hasDerivAt_id' x).rpow_const (p := P.r / P.ρ) (Or.inl hx.ne')).const_mul C)

private lemma weighted_vc (P : Params) (C : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - P.r / P.ρ) * ((1 + C * (P.r / P.ρ) * x ^ (P.r / P.ρ - 1)) - 1)
      = C * (P.r / P.ρ) := by
  rw [add_sub_cancel_left, mul_left_comm, ← Real.rpow_add hx]
  ring_nf
  simp

private lemma weighted_le (P : Params) (C : ℝ) {x : ℝ} (hx : 0 < x) (d : ℝ → ℝ) :
    d x ≤ 1 + C * (P.r / P.ρ) * x ^ (P.r / P.ρ - 1) ↔
      U (1 - P.r / P.ρ) d x ≤ C * (P.r / P.ρ) := by
  conv_rhs => rw [← weighted_vc P C hx, U, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx _),
    sub_le_sub_iff_right]

private lemma match_of_mem {th w : ℝ} (ht : 0 < th)
    (hw : w ∈ Ico (P.thetaBar th) (P.wtil th)) : P.MatchPair th (P.matchPair th) := by
  have hb : 0 ≤ P.thetaBar th := by
    unfold Params.thetaBar
    generalize he : {z | _} = S
    rcases S.eq_empty_or_nonempty with hs | hs
    · rw [hs, Real.sInf_empty]
    apply le_csInf hs
    intro z hz
    rw [← he] at hz
    exact (ht.trans hz.1).le
  have hp := (hb.trans hw.1).trans_lt hw.2
  unfold Params.wtil Params.matchPair at hp
  unfold Params.matchPair
  split
  · rename_i h; exact Classical.choose_spec h
  · rename_i h; simp [h] at hp

private lemma crossing (hP : P.Standing) {th : ℝ} (ht : 0 < th)
    (hm : P.MatchPair th (P.matchPair th))
    (hψ : P.psi th = P.K) (hbt : P.thetaBar th < P.wtil th)
    (h : Regular (1 - P.r / P.ρ) (P.wtil th) (P.calV (P.wtil th)) d) :
    0 < P.thetaBar th ∧
    U (1 - P.r / P.ρ) d (P.thetaBar th) ≤ P.Cof th * (P.r / P.ρ) ∧
    AntitoneOn (U (1 - P.r / P.ρ) d) (Icc (P.thetaBar th) (P.wtil th)) := by
  let k := 1 - P.r / P.ρ
  let L := P.Cof th * (P.r / P.ρ)
  let S := {x | th < x ∧ U k d x ≤ L}
  have hT : th < P.wtil th := hm.1.1
  have de : d th = 1 + P.Cof th * (P.r / P.ρ) * th ^ (P.r / P.ρ - 1) :=
    (d1_eq ht (h.df th ht)).symm.trans (hm.2.2.trans (vc_deriv P (P.Cof th) ht).deriv)
  have et : U k d th = L := by
    rw [U, de]; exact weighted_vc P (P.Cof th) ht
  have ne : S.Nonempty := by
    refine ⟨P.wtil th,hT,?_⟩
    rw [← et, U, U, h.zero _ le_rfl]
    have he := Real.rpow_le_rpow ht.le hT.le (k_nonneg hP)
    exact (mul_le_mul_of_nonpos_right he (show (0 : ℝ) - 1 ≤ 0 by norm_num)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (h.lower th ht) le_rfl)
        (Real.rpow_pos_of_pos ht k).le)
  have eb : P.thetaBar th = sInf S := by
    unfold Params.thetaBar
    congr 1
    ext x
    simp only [S, mem_ofPred_eq]
    refine and_congr_right fun hx => ?_
    have hx0 := ht.trans hx
    rw [d1_eq hx0 (h.df _ hx0)]
    exact weighted_le P (P.Cof th) hx0 d
  have lb : th ∈ lowerBounds S := fun _ hz => hz.1.le
  have hb : th ≤ P.thetaBar th := eb.ge.trans' (le_csInf ne lb)
  have htb : th < P.thetaBar th := by
    apply hb.lt_of_ne
    intro he
    have he' : P.calV (P.wtil th) th = P.Vc (P.Cof th) th := hm.2.1
    rw [Params.psi, ← he, he', Params.Vc, sub_self] at hψ
    exact hP.2.2.1.ne hψ
  have level : U k d (P.thetaBar th) ≤ L := by
    have hu : ContinuousOn (U k d) (Ici th) := fun z hz =>
      (U_cont (ht.trans_le hz) (h.cd _ (ht.trans_le hz))).continuousWithinAt
    have hc := isClosed_Ici.isClosed_le hu (continuousOn_const (c := L))
    have H : P.thetaBar th ∈ closure S := eb.symm ▸ csInf_mem_closure ne ⟨th,lb⟩
    exact (closure_minimal (show S ⊆ {z ∈ Ici th | U k d z ≤ L} from
      fun z hz => ⟨hz.1.le,hz.2⟩) hc H).2
  obtain ⟨a,ha,hab⟩ := exists_between htb
  have hlo : L < U k d a := by
    by_contra! hn
    exact hab.not_ge (eb.trans_le (csInf_le ⟨th,lb⟩ (show a ∈ S from ⟨ha,hn⟩)))
  exact ⟨ht.trans htb, level, h.shape (ht.trans ha) hab hbt (level.trans_lt hlo)⟩

private lemma vc_identity (hP : P.Standing) (C : ℝ) {w : ℝ} (hw : 0 < w) :
    P.r * P.Vc C w - P.ρ * w * (1 + C * (P.r / P.ρ) * w ^ (P.r / P.ρ - 1)) +
      (P.ρ - P.r) * w - P.R * P.μlow = 0 := by
  have hp := rho_pos hP
  have hr := hP.2.2.2.1.1
  rw [Params.Vc, Params.vlow, Real.rpow_sub_one hw.ne']
  field_simp
  ring

private lemma at_join (hP : P.Standing) {b C : ℝ} (hb : 0 < b)
    (he : P.calV T b - P.K = P.Vc C b) : 0 ≤ P.A0 (P.V046 C T b) b := by
  have hh : HasDerivWithinAt (P.V046 C T b)
      (1 + C * (P.r / P.ρ) * b ^ (P.r / P.ρ - 1)) (Iic b) b := by
    apply (vc_deriv P C hb).hasDerivWithinAt.congr
    · intro z hz
      rcases (show z ≤ b from hz).eq_or_lt with rfl | hl
      · simpa [Params.V046] using he
      rw [Params.V046, if_pos hl]
    · simpa [Params.V046] using he
  rw [Params.A0, hh.derivWithin (uniqueDiffWithinAt_Iic b), Params.V046, if_neg (lt_irrefl b),
    he, vc_identity hP C hb]

-- Compare at w with the suspension solution whose slope agrees at w.
private lemma after_join (hP : P.Standing) {b C w : ℝ} (hb : 0 < b) (hbw : b < w)
    (hwt : w < T) (he : P.calV T b - P.K = P.Vc C b)
    (h : Regular (1 - P.r / P.ρ) T (P.calV T) d)
    (lev : U (1 - P.r / P.ρ) d b ≤ C * (P.r / P.ρ))
    (anti : AntitoneOn (U (1 - P.r / P.ρ) d) (Icc b T)) :
    0 ≤ P.A0 (P.V046 C T b) w := by
  have hw := hb.trans hbw
  have hp := div_pos hP.2.2.2.1.1 (rho_pos hP)
  let M := U (1 - P.r / P.ρ) d w / (P.r / P.ρ)
  have ew : M * (P.r / P.ρ) = U (1 - P.r / P.ρ) d w := div_mul_cancel₀ _ hp.ne'
  have hwi : w ∈ Icc b T := ⟨hbw.le,hwt.le⟩
  have mc : M ≤ C := (div_le_iff₀ hp).mpr
    ((anti (left_mem_Icc.mpr (hbw.trans hwt).le) hwi hbw.le).trans lev)
  have dw : d w = 1 + M * (P.r / P.ρ) * w ^ (P.r / P.ρ - 1) := by
    have eq := (weighted_vc P M hw).trans ew
    exact (sub_left_inj.mp (mul_left_cancel₀ (Real.rpow_pos_of_pos hw _).ne' eq)).symm
  let G := fun z => P.calV T z - P.Vc M z
  have dg : ∀ z, 0 < z → HasDerivAt G
      (d z - (1 + M * (P.r / P.ρ) * z ^ (P.r / P.ρ - 1))) z :=
    fun z hz => (h.df z hz).sub (vc_deriv P M hz)
  have mg : MonotoneOn G (Icc b w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b w)
    · exact fun z hz => (dg z (hb.trans_le hz.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun z hz => (dg z (hb.trans hz.1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz
    have hz0 := hb.trans hz.1
    rw [(dg z hz0).deriv]
    apply sub_nonneg.mpr
    apply (sub_le_sub_iff_right (1 : ℝ)).mp
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hz0 (1-P.r/P.ρ))).mp
    rw [weighted_vc P M hz0, ew]
    exact anti ⟨hz.1.le,(hz.2.trans hwt).le⟩ hwi hz.2.le
  have lo : P.Vc M b ≤ P.Vc C b :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right mc (Real.rpow_pos_of_pos hb _).le)
  have hi := mg (left_mem_Icc.mpr hbw.le) (right_mem_Icc.mpr hbw.le) hbw.le
  dsimp [G] at hi
  have hv : P.Vc M w ≤ P.calV T w - P.K := by linarith only [he,lo,hi]
  have hj : HasDerivAt (P.V046 C T b) (d w) w := by
    apply ((h.df w hw).sub_const P.K).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hbw] with z hz
    rw [Params.V046, if_neg (not_lt.mpr (le_of_lt hz))]
  rw [Params.A0, hj.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic w),
    Params.V046, if_neg (not_lt.mpr hbw.le), dw]
  linarith only [mul_le_mul_of_nonneg_left hv hP.2.2.2.1.1.le, vc_identity hP M hw]

theorem solution (P : Params) (hP : P.Standing) (th : ℝ)
    (hcase : (P.Condition1 ∧ P.K < P.Kbar1 ∧ th ∈ Set.Ioo 0 P.theta0) ∨
      (P.Condition2 ∧ P.K < P.Klow ∧ th ∈ Set.Ioo P.thetaBreve P.theta0C2))
    (hψ : P.psi th = P.K) :
    ∀ w ∈ Set.Ico (P.thetaBar th) (P.wtil th),
      0 ≤ P.A0 (P.V046 (P.Cof th) (P.wtil th) (P.thetaBar th)) w := by
  intro w hw
  have ht : 0 < th := by
    rcases hcase with h | h
    · exact h.2.2.1
    exact (breve_nonneg hP h.1).trans_lt h.2.2.1
  have hm := match_of_mem ht hw
  obtain ⟨d,h⟩ := cal_regular hP (T := P.wtil th) (ht.trans hm.1.1) hm.1.2
  obtain ⟨hb,hl,ha⟩ := crossing hP ht hm hψ (hw.1.trans_lt hw.2) h
  have he : P.calV (P.wtil th) (P.thetaBar th) - P.K = P.Vc (P.Cof th) (P.thetaBar th) :=
    sub_eq_iff_eq_add'.mpr ((sub_eq_iff_eq_add.mp hψ))
  rcases hw.1.eq_or_lt with rfl | hn
  · exact at_join hP hb he
  exact after_join hP hb hn hw.2 he h hl ha

end
