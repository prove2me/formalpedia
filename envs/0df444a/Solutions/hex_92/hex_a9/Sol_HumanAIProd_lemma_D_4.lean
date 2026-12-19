-- Prove2me | solution 1 for HumanAIProd.lemma_D_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:57:01.568921+00:00
-- url     : https://prove2.me/submissions/10958126-4222-460f-b633-f67c2521a31e

import Mathlib
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

open HumanAIProd Set Filter

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩


private lemma capped {β γ s a q : ℝ} (hγ : 0 < γ) (hβ : γ < β) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    effort (fun x => min 1 (β*x)) (fun s a => s+a) γ s a q =
      if γ ≤ (1-q)*β then max (1/β-s) 0 else max (1/β-s-a) 0 := by
  let f := fun e => q*min 1 (β*(e+(s+a))) + (1-q)*min 1 (β*(e+s)) - γ*e
  have hp := hγ.trans hβ
  have hq0 := sub_nonneg.2 hq'
  have upper (e : ℝ) : f e ≤ 1 - γ*e := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+(s+a)))) hq,
      mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+s))) hq0]
  have mid (e : ℝ) : f e ≤ q + (1-q)*β*(e+s) - γ*e := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (β*(e+(s+a)))) hq,
      mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(e+s))) hq0]
  have late (x : ℝ) (hx : 0 ≤ x) (hx' : 1/β-s ≤ x) (h : ∀ y, 0 ≤ y → y < x → f y ≤ f x) :
      largestMaximizer f = x := by
    have he : f x = 1 - γ*x := by
      have h1 : 1 ≤ β*(x+s) := (div_le_iff₀' hp).1 (by linarith)
      have h2 : 1 ≤ β*(x+(s+a)) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
      unfold f
      rw [min_eq_left h1, min_eq_left h2]
      ring
    refine identify f x hx ?_ ?_
    · intro y hy
      rcases lt_or_ge y x with hl|hl
      · exact h y hy hl
      rw [he]
      exact (upper y).trans (by nlinarith)
    · intro y hy
      rw [he]
      exact (upper y).trans_lt (by nlinarith)
  unfold effort
  simp only [add_zero]
  split_ifs with hc
  · apply late _ (le_max_right _ _) (le_max_left _ _)
    intro y hy hl
    have h := (lt_max_iff.mp hl).resolve_right hy.not_gt
    rw [max_eq_left (hy.trans h.le)]
    have h1 : β*(1/β-s+s) = 1 := by rw [sub_add_cancel,mul_div_cancel₀ _ hp.ne']
    have h2 : 1 ≤ β*(1/β-s+(s+a)) := h1.ge.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    refine (mid y).trans ?_
    unfold f
    rw [min_eq_left h2, h1, min_self]
    linarith only [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h.le), congrArg (fun t => (1-q)*t) h1]
  · by_cases h : 1/β-s ≤ 0
    · rw [max_eq_right (by linarith : 1/β-s-a ≤ 0)]
      exact late _ le_rfl h (fun _ hy hy' => (hy.not_gt hy').elim)
    let x := max (1/β-s-a) 0
    have hx : 0 ≤ x := le_max_right _ _
    have hx' : x ≤ 1/β-s := max_le (by linarith) (by linarith)
    have hj : 1/β-s-a ≤ x := le_max_left _ _
    have he : f x = q + (1-q)*β*(x+s) - γ*x := by
      have h1 : β*(x+s) ≤ 1 := (le_div_iff₀' hp).1 (by linarith)
      have h2 : 1 ≤ β*(x+(s+a)) := (div_le_iff₀' hp).1 (by linarith)
      unfold f
      rw [min_eq_left h2, min_eq_right h1]
      ring
    have dec (y : ℝ) (hy : x < y) : f y < f x := by
      rw [he]
      exact (mid y).trans_lt (by linarith only [mul_pos (sub_pos.mpr (not_le.mp hc)) (sub_pos.mpr hy)])
    refine identify f x hx ?_ dec
    intro y hy
    rcases le_or_gt y x with hle | hle
    · rcases hle.eq_or_lt with rfl|hlt
      · exact le_rfl
      have hu := (lt_max_iff.mp hlt).resolve_right hy.not_gt
      have ht : β*(x+(s+a)) = 1 := by
        dsimp [x]
        rw [max_eq_left (hy.trans hu.le), show 1/β-s-a+(s+a) = 1/β by ring,mul_div_cancel₀ _ hp.ne']
      rw [he]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(y+(s+a)))) hq,
        mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (β*(y+s))) hq0,
        mul_nonneg (sub_nonneg.2 hβ.le) (sub_nonneg.2 hle),congrArg (fun t => q*t) ht]
    exact (dec y hle).le

private lemma weights {q v : ℝ} (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    0 ≤ sigA (fun _ => v) q s ∧ 0 ≤ sig0 (fun _ => v) q s ∧
    postA (fun _ => v) q s ∈ Icc (0:ℝ) 1 ∧ post0 (fun _ => v) q s ∈ Icc (0:ℝ) 1 := by
  have pos : 0 ≤ v := by linarith
  have a := mul_nonneg hq.1 pos
  have b := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hv')
  have c := mul_nonneg hq.1 (sub_nonneg.mpr hv')
  have d := mul_nonneg (sub_nonneg.mpr hq.2) pos
  have sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x / (x+y) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hx (add_nonneg hx hy), ?_⟩
    rcases (add_nonneg hx hy).eq_or_lt with h|h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_iff₀ h).mpr (by linarith)
  exact ⟨add_nonneg a b, add_nonneg c d, sub a b, sub c d⟩


private lemma capSignal {β γ q : ℝ} {v : ℝ → ℝ} (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q)
    (hv : IsAccuracyWeak v) (hω : 0 ≤ omega β γ q) (hq : q < 1/2)
    {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    effortV (fun x => min 1 (β*x)) γ v s a q =
      if v s ≤ critLevel β γ q then max (1/β-s) 0 else
      (1-((1-2*q)*v s+q))*max (1/β-s-a) 0 + ((1-2*q)*v s+q)*max (1/β-s) 0 := by
  obtain ⟨h0,h1⟩ := hv.range s hs
  have hq' : 0 < 1-q := by linarith
  have hp : 0 < β-γ := by linarith
  have hs' : 0 < v s := by linarith
  have hA : 0 < sigA v q s := add_pos_of_pos_of_nonneg (mul_pos hq0 hs')
    (mul_nonneg hq'.le (sub_nonneg.2 h1))
  have hB : 0 < sig0 v q s := add_pos_of_nonneg_of_pos (mul_nonneg hq0.le (sub_nonneg.2 h1))
    (mul_pos hq' hs')
  have posK : 0 < Kconst β γ q + 1 := by unfold Kconst; positivity
  have eqA : γ ≤ (1-postA v q s)*β ↔ v s ≤ critLevel β γ q := by
    rw [critLevel,if_neg hω.not_gt,le_div_iff₀ posK]
    unfold postA Kconst
    unfold sigA at hA
    field_simp
    constructor <;> intro h <;> linarith
  have eqB : γ ≤ (1-post0 v q s)*β := by
    unfold post0
    unfold sig0 at hB
    rw [sub_mul,one_mul,div_mul_eq_mul_div,le_sub_comm]
    apply (div_le_iff₀ hB).2
    unfold omega at hω
    linarith only [mul_nonneg hω hs'.le,
      mul_nonneg (mul_pos hq0 hγ).le (show 0 ≤ 2*v s-1 by linarith)]
  obtain ⟨_,_,u,w⟩ := weights h0 h1 (show q ∈ Icc (0:ℝ) 1 from ⟨hq0.le,by linarith⟩) s
  unfold effortV
  rw [capped hγ hβ ha (show 0 ≤ postA v q s from u.1) u.2,
    capped hγ hβ ha (show 0 ≤ post0 v q s from w.1) w.2,if_pos eqB,if_congr eqA rfl rfl]
  unfold sigA sig0
  split <;> ring

private lemma above {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∀ᶠ y in nhdsWithin x (Ioi x), f x < f y := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually (lt_mem_nhds hd)),
    self_mem_nhdsWithin] with y hy hxy
  change 0 < slope f x y at hy
  rw [slope_def_field] at hy
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.2 hxy)).mp hy)

theorem solution (β γ q : ℝ) (v : ℝ → ℝ) (hγ : 0 < γ) (hβ : γ < β) (hq0 : 0 < q)
    (hv : IsAccuracyWeak v) (hω : 0 ≤ omega β γ q) (hq : q < 1 / 2)
    (st : ℝ) (hst : IsCritSkill v β γ q st) (hst1 : st < 1 / β) :
    ((1 - 2 * q) * v st + q < (1 / β - st) * ((1 - 2 * q) * deriv v st) →
        ∃ atil : ℝ, 0 < atil ∧ atil < 1 / β - st ∧
          (∀ abar, atil < abar → abar < 1 / β - st →
            NonMonotonic (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q)) ∧
          (∀ abar, 0 ≤ abar → abar ≤ atil →
            AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0))) ∧
      (¬ ((1 - 2 * q) * v st + q < (1 / β - st) * ((1 - 2 * q) * deriv v st)) →
        ∀ abar, 0 ≤ abar → abar < 1 / β - st →
          AntitoneOn (fun s => effortV (fun x => min 1 (β * x)) γ v s abar q) (Ici 0)) := by
  let T := 1/β
  let H := fun x => (1-2*q)*v x+q
  let d := fun x => (1-2*q)*deriv v x
  let F := fun x => H x * (T-x)
  let E := fun a x => effortV (fun x => min 1 (β*x)) γ v x a q
  have hst0 := hst.1.1
  have hT : st < T := hst1
  have hq' : 0 < 1-2*q := by linarith
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 < H x := by
    have h := (hv.range x hx).1
    exact add_pos (mul_pos hq' (by linarith)) hq0
  have ub (x : ℝ) (hx : 0 ≤ x) : H x ≤ 1 := by
    unfold H
    nlinarith [mul_le_mul_of_nonneg_left (hv.range x hx).2 hq'.le]
  have hd (x : ℝ) : HasDerivAt H (d x) x :=
    (((hv.diff x).hasDerivAt.const_mul (1-2*q)).add_const q)
  have hF (x : ℝ) : HasDerivAt F ((T-x)*d x-H x) x := by
    convert! (hd x).mul ((hasDerivAt_id' x).const_sub T) using 1
    ring
  have sat (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : T ≤ x) : E a x = 0 := by
    unfold E
    rw [capSignal hγ hβ hq0 hv hω hq hx ha,max_eq_right (show 1/β-x ≤ 0 from sub_nonpos.2 hx'),
      max_eq_right (by change T-x-a ≤ 0; linarith)]
    split <;> ring
  have nonmono (a : ℝ) (ha : 0 ≤ a) : ¬ MonotoneOn (E a) (Ici 0) := by
    intro hm
    have h := hm hst0 (hst0.trans hT.le) hT.le
    rw [sat a T ha (hst0.trans hT.le) le_rfl] at h
    unfold E at h
    rw [capSignal hγ hβ hq0 hv hω hq hst0 ha,max_eq_left (sub_nonneg.2 hst1.le)] at h
    split at h
    · linarith
    · have ht := mul_pos (pos st hst0) (sub_pos.2 hT)
      have hn := mul_nonneg (sub_nonneg.2 (ub st hst0)) (le_max_right (1/β-st-a) 0)
      change (1-H st)*max (1/β-st-a) 0 + H st * (T-st) ≤ 0 at h
      linarith only [ht,hn,h]
  have ss (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ T) : E a x ≤ T-x := by
    unfold E
    rw [capSignal hγ hβ hq0 hv hω hq hx ha,max_eq_left (sub_nonneg.2 hx')]
    split
    · exact le_rfl
    · have hm : max (T-x-a) 0 ≤ T-x := max_le (by linarith) (by linarith)
      change (1-H x)*max (T-x-a) 0 + H x * (T-x) ≤ T-x
      linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 (ub x hx))]
  have hi (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ T) (hvx : critLevel β γ q < v x)
      (hl : T-x ≤ a) : E a x = F x := by
    unfold E
    rw [capSignal hγ hβ hq0 hv hω hq hx ha,if_neg hvx.not_ge,max_eq_left (sub_nonneg.2 hx'),
      max_eq_right (sub_nonpos.mpr hl),mul_zero,zero_add]
  have below (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : H y-H x ≤ d x * (y-x) := by
    have h := hv.concave.slope_le_deriv hx (hx.trans hxy.le) hxy (hv.diff x)
    rw [slope_def_field] at h
    unfold H d
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.2 hxy)).1 h) hq'.le]
  have monoF (x y : ℝ) (hx : st ≤ x) (hxy : x < y) (hy : y ≤ T)
      (hl : (T-x)*d x ≤ H x) : F y ≤ F x := by
    have hx0 := hst0.trans hx
    have hm : H x ≤ H y := by
      unfold H
      linarith only [mul_le_mul_of_nonneg_left (hv.mono hx0 (hx0.trans hxy.le) hxy.le) hq'.le]
    unfold F
    linarith only [mul_le_mul_of_nonneg_right (below x y hx0 hxy) (sub_nonneg.2 (hxy.le.trans hy)),
      mul_le_mul_of_nonneg_right hl (sub_nonneg.2 hxy.le),mul_le_mul_of_nonneg_right hm (sub_nonneg.2 hxy.le)]
  have extend (u x : ℝ) (hu : 0 ≤ u) (hux : u ≤ x) (hx : x ≤ T)
      (hl : (T-u)*d u ≤ H u) : (T-x)*d x ≤ H x := by
    have hm : H u ≤ H x := by
      unfold H
      linarith only [mul_le_mul_of_nonneg_left (hv.mono hu (hu.trans hux) hux) hq'.le]
    have hn : d x ≤ d u := mul_le_mul_of_nonneg_left
      (hv.concave.antitoneOn_deriv (fun t _ => hv.diff t) hu (hu.trans hux) hux) hq'.le
    rcases le_total (d x) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx) h).trans (pos x (hu.trans hux)).le
    · exact (mul_le_mul (sub_le_sub_left hux T) hn h (sub_nonneg.2 (hux.trans hx))).trans (hl.trans hm)

  have reduce (a : ℝ) (ha : 0 ≤ a)
      (h : ∀ x y, st ≤ x → x < y → y < T → critLevel β γ q < v x → critLevel β γ q < v y → E a y ≤ E a x) :
      AntitoneOn (E a) (Ici 0) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    rcases le_or_gt T y with hty|hty
    · rw [sat a y ha hy hty]
      unfold E
      rw [capSignal hγ hβ hq0 hv hω hq hx ha]
      split
      · exact le_max_right _ _
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 (ub x hx)) (le_max_right _ _))
          (mul_nonneg (pos x hx).le (le_max_right _ _))
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    rcases le_or_gt (v x) (critLevel β γ q) with hvx|hvx
    · calc
        E a y ≤ T-y := ss a y ha hy hty.le
        _ ≤ T-x := sub_le_sub_left hxy _
        _ = E a x := by
          unfold E
          rw [capSignal hγ hβ hq0 hv hω hq hx ha,if_pos hvx,max_eq_left (sub_nonneg.2 (hxy.trans hty.le))]
    exact h x y (hst.2 ⟨hx,hvx.le⟩) hlt hty hvx (hvx.trans_le (hv.mono hx hy hxy))
  have start (hd0 : 0 < d st) : ∀ᶠ y in nhdsWithin st (Ioi st), critLevel β γ q < v y := by
    have hp : 0 < deriv v st := pos_of_mul_pos_right hd0 hq'.le
    filter_upwards [above (hv.diff st).hasDerivAt hp] with y hy using hst.1.2.trans_lt hy
  have rise (a : ℝ) (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hf : HasDerivAt f r st)
      (he : E a =ᶠ[nhdsWithin st (Ioi st)] f) : ¬ AntitoneOn (E a) (Ici 0) := by
    intro hm
    obtain ⟨y,hy,hye,hy'⟩ := ((above hf hr).and (he.and self_mem_nhdsWithin)).exists
    have ht := (hf.continuousAt.eventually (gt_mem_nhds hy)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi st))
    have near : ∀ᶠ x in nhdsWithin st (Ioi st), st < x ∧ x < y := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show st < y from hy'))] with x h1 h2 using ⟨h1,h2⟩
    obtain ⟨x,hx,hxe,hx',hxy⟩ := (ht.and (he.and near)).exists
    have h := hm (hst0.trans (show st < x from hx').le) (hst0.trans (show st < y from hy').le) (show x < y from hxy).le
    rw [hxe,hye] at h
    exact (show f x < f y from hx).not_ge h

  let G := fun a x => T-x-a+H x*a
  have lo (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hvx : critLevel β γ q < v x)
      (hl : a ≤ T-x) : E a x = G a x := by
    have hx' := ha.trans hl
    unfold E
    rw [capSignal hγ hβ hq0 hv hω hq hx ha,if_neg hvx.not_ge,max_eq_left hx',max_eq_left (sub_nonneg.2 hl)]
    unfold G H T
    ring
  have dn (a : ℝ) (ha : 0 ≤ a) (ha' : a < T-st) (hga : a*d st ≤ 1)
      (hfa : a*d (T-a) ≤ H (T-a)) : AntitoneOn (E a) (Ici 0) := by
    apply reduce a ha
    intro x y hx hxy hy hvx hvy
    have hx0 := hst0.trans hx
    have hy0 := hx0.trans hxy.le
    have downG (z : ℝ) (hz : x < z) (hz' : z ≤ T-a) : E a z ≤ E a x := by
      rw [lo a z ha (hx0.trans hz.le) (hvx.trans_le (hv.mono hx0 (hx0.trans hz.le) hz.le)) (by linarith),
        lo a x ha hx0 hvx (by linarith)]
      have hd' : d x ≤ d st := mul_le_mul_of_nonneg_left
        (hv.concave.antitoneOn_deriv (fun t _ => hv.diff t) hst0 hx0 hx) hq'.le
      have bound := (mul_le_mul_of_nonneg_left hd' ha).trans hga
      unfold G
      linarith only [mul_le_mul_of_nonneg_left (below x z hx0 hz) ha,
        mul_le_mul_of_nonneg_right bound (sub_nonneg.2 hz.le)]
    have downF (z : ℝ) (hz : T-a ≤ z) (hz' : z < y) (hvz : critLevel β γ q < v z) : E a y ≤ E a z := by
      have hz0 : st ≤ z := by linarith
      rw [hi a z ha (hst0.trans hz0) (by linarith) hvz (by linarith),hi a y ha hy0 hy.le hvy (by linarith)]
      exact monoF z y hz0 hz' hy.le (extend (T-a) z (by linarith) hz (by linarith) (by linarith))
    rcases le_or_gt y (T-a) with he|he
    · exact downG y hxy he
    rcases le_or_gt (T-a) x with hl|hl
    · exact downF x hl hxy hvx
    exact (downF (T-a) le_rfl he (hvx.trans_le (hv.mono hx0 (hx0.trans hl.le) hl.le))).trans
      (downG (T-a) hl le_rfl)
  constructor
  · intro cond
    have h' : H st < (T-st)*d st := cond
    have hd0 := pos_of_mul_pos_right ((pos st hst0).trans h') (sub_nonneg.2 hT.le)
    have cont : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) cont.continuousOn
    have hstt : st < t := by
      obtain ⟨z,hz,hz',hzT⟩ := ((above (hF st) (sub_pos.2 h')).and
        (show ∀ᶠ z in nhdsWithin st (Ioi st), st < z ∧ z < T by
          filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with z h1 h2 using ⟨h1,h2⟩)).exists
      exact lt_of_le_of_ne ht.1 fun h => (hz.trans_le (hmax ⟨hz'.le,hzT.le⟩)).ne (congrArg F h)
    have htt : t < T := by
      refine lt_of_le_of_ne ht.2 ?_
      intro h
      have hh : 0 < F t := (mul_pos (pos st hst0) (sub_pos.2 hT)).trans_le (hmax ⟨le_rfl,hT.le⟩)
      simp [F,h] at hh
    have opt : (T-t)*d t-H t = 0 := by
      have hm : IsLocalMax F t := hmax.isLocalMax (Icc_mem_nhds hstt htt)
      exact hm.hasDerivAt_eq_zero (hF t)
    have ht0 := hst0.trans hstt.le
    have hdt : 0 < d t := pos_of_mul_pos_right (by linarith [pos t ht0] : 0 < (T-t)*d t) (sub_nonneg.2 htt.le)
    refine ⟨min (1/d st) (T-t),lt_min (one_div_pos.2 hd0) (sub_pos.2 htt),
      (min_le_right _ _).trans_lt (by linarith),?_,?_⟩
    · intro a ha ha'
      have ha0 : 0 ≤ a := (lt_min (one_div_pos.2 hd0) (sub_pos.2 htt)).le.trans ha.le
      refine ⟨nonmono a ha0,?_⟩
      rcases min_lt_iff.mp ha with h|h
      · have hg : HasDerivAt (G a) (a*d st - 1) st := by
          convert! ((((hasDerivAt_id' st).const_sub T).sub_const a).add ((hd st).mul_const a)) using 1
          ring
        refine rise a (G a) _ (sub_pos.2 ((div_lt_iff₀ hd0).mp h)) hg ?_
        have ht' : st < T-a := by change a < T-st at ha'; linarith
        filter_upwards [start hd0,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')] with z hz hz' hzt
        exact lo a z ha0 (hst0.trans (show st < z from hz').le) hz (by linarith [show z < T-a from hzt])
      · intro hm
        let z := T-a
        have hz : st < z := by change a < T-st at ha'; dsimp [z]; linarith
        have hzt : z < t := by dsimp [z]; linarith
        have hz0 := hst0.trans hz.le
        obtain ⟨u,hu,hu0,huz⟩ := ((start hd0).and
          (show ∀ᶠ u in nhdsWithin st (Ioi st), st < u ∧ u < z by
            filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)] with u h1 h2 using ⟨h1,h2⟩)).exists
        have hvz := hu.trans_le (hv.mono (hst0.trans hu0.le) hz0 huz.le)
        have ht' := hm hz0 ht0 hzt.le
        change E a t ≤ E a z at ht'
        rw [hi a t ha0 ht0 htt.le (hvz.trans_le (hv.mono hz0 ht0 hzt.le)) h.le,
          hi a z ha0 hz0 (hzt.trans htt).le hvz (by dsimp [z]; linarith)] at ht'
        have slope' := hv.concave.deriv_le_slope hz0 ht0 hzt (hv.diff t)
        rw [slope_def_field] at slope'
        have hdiff : d t*(t-z) ≤ H t - H z := by
          unfold d H
          linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.2 hzt)).1 slope') hq'.le]
        unfold F at ht'
        linarith only [ht',mul_le_mul_of_nonneg_right hdiff (sub_nonneg.2 (hzt.trans htt).le),
          mul_pos hdt (sq_pos_of_pos (sub_pos.2 hzt)),congrArg (fun w => w*(t-z)) opt]
    · intro a ha ha'
      obtain ⟨ha1,ha2⟩ := le_min_iff.mp ha'
      apply dn a ha (by linarith) ((le_div_iff₀ hd0).1 ha1)
      have hh := extend t (T-a) ht0 (by linarith) (by linarith) (sub_nonpos.1 opt.le)
      linarith
  · intro cond a ha ha'
    have hc : (T-st)*d st ≤ H st := not_lt.1 cond
    apply dn a ha ha'
    · rcases le_total (d st) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos ha h).trans zero_le_one
      · exact (mul_le_mul_of_nonneg_right ha'.le h).trans (hc.trans (ub st hst0))
    · change a < T-st at ha'
      have hh := extend st (T-a) hst0 (by linarith) (by linarith) hc
      linarith
