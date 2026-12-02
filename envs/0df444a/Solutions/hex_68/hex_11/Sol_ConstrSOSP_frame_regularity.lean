-- Prove2me | solution 1 for ConstrSOSP.frame_regularity
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T13:43:13.390174+00:00
-- url     : https://prove2.me/submissions/2e00d04c-da69-40cb-890a-7b5a1064756e

import Mathlib
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_b8.hex_d0.Def_ConstrSOSP_gridN
import Definitions.hex_30.hex_74.Def_ConstrSOSP_Fnorm
import Definitions.hex_d1.hex_5b.Def_ConstrSOSP_Poly
import Definitions.hex_06.hex_b8.Def_ConstrSOSP_boxA
import Definitions.hex_d5.hex_07.Def_ConstrSOSP_boxB
import Definitions.hex_02.hex_ad.Def_ApproxVI_euclNorm
import Definitions.hex_4f.hex_f1.Def_ParamSDPTraj_frob
import Definitions.hex_73.hex_76.Def_ConstrSOSP_gradVec
import Definitions.hex_cd.hex_db.Def_ConstrSOSP_hessMat
import Definitions.hex_e9.hex_da.Def_ConstrSOSP_fGrid
import Definitions.hex_2f.hex_fe.Def_ConstrSOSP_epsF
import Definitions.hex_1d.hex_61.Def_ConstrSOSP_sqrtEpsF
import Definitions.hex_c9.hex_5b.Def_ConstrSOSP_IsSOSP2


namespace GridEdge
open ConstrSOSP
private abbrev E := Fin 2 → ℝ

noncomputable def patch (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) : ℝ :=
  fsigma (-1 / 2) (fun i j => val (a + (i : ℕ)) (b + (j : ℕ)))
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 0)
    (fun i j => grad (a + (i : ℕ)) (b + (j : ℕ)) 1) (p 0 - a) (p 1 - b)

theorem patch_smooth (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (a b : ℤ) :
    ContDiff ℝ 2 (patch val grad a b) := by
  unfold patch fsigma
  simp only [Fin.sum_univ_two, if_true, Fin.isValue, one_ne_zero, if_false]
  fun_prop

private def match₂ (f g : E → ℝ) (p : E) : Prop :=
  f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
    fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p

private theorem smooth_der {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private theorem vanish {f n r : E → ℝ} (hf : ContDiff ℝ 2 f) (hn : ContDiff ℝ 2 n)
    (hr : ContDiff ℝ 2 r) (p : E) (hp : n p = 0) :
    match₂ (fun t => f t + n t ^ 3 * r t) f p := by
  let A := fun t => n t * n t
  let B := fun t => n t * r t
  have hA : ContDiff ℝ 2 A := hn.mul hn
  have hB : ContDiff ℝ 2 B := hn.mul hr
  have da := hA.differentiable (by norm_num)
  have db := hB.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have ha : A p = 0 := by simp [A, hp]
  have hb : B p = 0 := by simp [B, hp]
  have had : fderiv ℝ A p = 0 := by
    have dn := hn.differentiable (by norm_num) p
    simp [A, fderiv_fun_mul dn dn, hp]
  have eqf : (fun t => f t + n t ^ 3 * r t) = fun t => f t + A t * B t := by
    funext t
    dsimp [A, B]
    ring
  rw [eqf]
  have eqd : fderiv ℝ (fun t => f t + A t * B t) = fun t =>
      fderiv ℝ f t + (A t • fderiv ℝ B t + B t • fderiv ℝ A t) := by
    funext t
    change fderiv ℝ (f + A * B) t = _
    rw [fderiv_add (df t) ((da t).mul (db t)), fderiv_mul (da t) (db t)]
  unfold match₂
  rw [eqd]
  refine ⟨by simp [ha], by simp [ha, hb], ?_⟩
  have dA := smooth_der hA
  have dB := smooth_der hB
  change fderiv ℝ (fderiv ℝ f + (A • fderiv ℝ B + B • fderiv ℝ A)) p = _
  rw [fderiv_add (smooth_der hf p) (((da p).smul (dB p)).add ((db p).smul (dA p))),
    fderiv_add ((da p).smul (dB p)) ((db p).smul (dA p)),
    fderiv_smul (da p) (dB p), fderiv_smul (db p) (dA p)]
  simp [ha, hb, had]

private noncomputable def tailH (u v g h s x : ℝ) : ℝ :=
  10*(v-u)-6*g-4*h-s + x*(-15*(v-u)+8*g+7*h+s/2) + x^2*(6*(v-u)-3*g-3*h)

private noncomputable def H (u v g h s x : ℝ) : ℝ :=
  u + g*x + s/2*x^2 + x^3*tailH u v g h s x

private theorem reverseH (u v g h s x : ℝ) :
    H u v g h s (x+1) = H v u (-h) (-g) s (-x) := by
  unfold H tailH
  ring

private theorem hermiteGlue (u v w g h k n : E → ℝ) (s : ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (hn : ContDiff ℝ 2 n) (p : E) (hp : n p = 0) :
    match₂ (fun t => H (u t) (v t) (g t) (h t) s (n t+1))
      (fun t => H (v t) (w t) (h t) (k t) s (n t)) p := by
  let f := fun t => v t + h t*n t + s/2*n t^2
  have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  let l := fun t => -tailH (v t) (u t) (-h t) (-g t) s (-n t)
  let r := fun t => tailH (v t) (w t) (h t) (k t) s (n t)
  have hl : ContDiff ℝ 2 l := by dsimp [l, tailH]; fun_prop
  have hr : ContDiff ℝ 2 r := by dsimp [r, tailH]; fun_prop
  have left : (fun t => H (u t) (v t) (g t) (h t) s (n t+1)) =
      fun t => f t + n t^3*l t := by
    funext t
    rw [reverseH]
    dsimp [H, f, l]
    ring
  rw [left]
  obtain ⟨a,b,c⟩ := vanish hf hn hl p hp
  obtain ⟨d,e,q⟩ := vanish hf hn hr p hp
  exact ⟨a.trans d.symm, b.trans e.symm, c.trans q.symm⟩

private noncomputable def basis (t : ℝ) := 6*t^5-15*t^4+10*t^3
private noncomputable def wl (t : ℝ) := t-6*t^3+8*t^4-3*t^5
private noncomputable def wr (t : ℝ) := -4*t^3+7*t^4-3*t^5
private noncomputable def quad (t : ℝ) := t^2*(1-t)^2

private theorem foldBasis (t : ℝ) : 6*t^5-15*t^4+10*t^3 = basis t := rfl
private theorem foldWl (t : ℝ) : t-6*t^3+8*t^4-3*t^5 = wl t := rfl
private theorem foldWr (t : ℝ) : -4*t^3+7*t^4-3*t^5 = wr t := rfl
private theorem foldQuad (t : ℝ) : t^2*(1-t)^2 = quad t := rfl

private theorem Hform (u v g h s x : ℝ) : H u v g h s x =
    u*(1-basis x)+v*basis x+g*wl x+h*wr x+s/2*quad x := by
  unfold H tailH basis wl wr quad
  ring

private theorem verticalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 0 1) (η 0 0) (η 0 1) s y)
      (H (z 1 0) (z 1 1) (η 1 0) (η 1 1) s y)
      (H (ξ 0 0) (ξ 0 1) 0 0 0 y)
      (H (ξ 1 0) (ξ 1 1) 0 0 0 y) s x := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem horizontalForm (z ξ η : Fin 2 → Fin 2 → ℝ) (s x y : ℝ) :
    fsigma s z ξ η x y =
    H (H (z 0 0) (z 1 0) (ξ 0 0) (ξ 1 0) s x)
      (H (z 0 1) (z 1 1) (ξ 0 1) (ξ 1 1) s x)
      (H (η 0 0) (η 1 0) 0 0 0 x)
      (H (η 0 1) (η 1 1) 0 0 0 x) s y := by
  simp only [fsigma, Fin.sum_univ_two, Fin.isValue, if_true, one_ne_zero, if_false,
    foldBasis, foldWl, foldWr, foldQuad, Hform]
  ring

private theorem Hsmooth (u v g h s : ℝ) (t : E → ℝ) (ht : ContDiff ℝ 2 t) :
    ContDiff ℝ 2 (fun p => H u v g h s (t p)) := by
  unfold H tailH
  fun_prop

theorem vertical (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 0 = ((a+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad (a+1) b) p := by
  let t := fun q : E => q 1 - (b : ℝ)
  let n := fun q : E => q 0 - ((a+1 : ℤ) : ℝ)
  let V := fun (i : ℤ) (q : E) =>
    H (val i b) (val i (b+1)) (grad i b 1) (grad i (b+1) 1) (-1/2) (t q)
  let G := fun (i : ℤ) (q : E) =>
    H (grad i b 0) (grad i (b+1) 0) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (i : ℤ) : patch val grad i b = fun q =>
      H (V i q) (V (i+1) q) (G i q) (G (i+1) q) (-1/2) (q 0 - i) := by
    funext q
    unfold patch
    rw [verticalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 0 - (a : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

theorem horizontal (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ)
    (a b : ℤ) (p : Fin 2 → ℝ) (hp : p 1 = ((b+1 : ℤ) : ℝ)) :
    match₂ (patch val grad a b) (patch val grad a (b+1)) p := by
  let t := fun q : E => q 0 - (a : ℝ)
  let n := fun q : E => q 1 - ((b+1 : ℤ) : ℝ)
  let V := fun (j : ℤ) (q : E) =>
    H (val a j) (val (a+1) j) (grad a j 0) (grad (a+1) j 0) (-1/2) (t q)
  let G := fun (j : ℤ) (q : E) =>
    H (grad a j 1) (grad (a+1) j 1) 0 0 0 (t q)
  have ht : ContDiff ℝ 2 t := by dsimp [t]; fun_prop
  have hn : ContDiff ℝ 2 n := by dsimp [n]; fun_prop
  have hv (i) : ContDiff ℝ 2 (V i) := Hsmooth _ _ _ _ _ _ ht
  have hg (i) : ContDiff ℝ 2 (G i) := Hsmooth _ _ _ _ _ _ ht
  have form (j : ℤ) : patch val grad a j = fun q =>
      H (V j q) (V (j+1) q) (G j q) (G (j+1) q) (-1/2) (q 1 - j) := by
    funext q
    unfold patch
    rw [horizontalForm]
    simp [V, G, t]
  rw [form, form]
  have d (q : E) : q 1 - (b : ℝ) = n q + 1 := by simp [n]; ring
  simp_rw [d]
  exact hermiteGlue _ _ _ _ _ _ n _ (hv _) (hv _) (hv _) (hg _) (hg _) (hg _) hn p
    (sub_eq_zero.mpr hp)

end GridEdge

open Filter Topology

namespace ConstrSOSP

private noncomputable def gridCellIdx (lo hi : ℤ) (x : ℝ) : ℤ :=
  max lo (min (hi - 1) ⌊x⌋)

private theorem gridCellIdx_eventually (lo hi : ℤ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, gridCellIdx lo hi y = gridCellIdx lo hi x ∨
      (gridCellIdx lo hi y + 1 = gridCellIdx lo hi x ∧
        x = (gridCellIdx lo hi x : ℝ)) := by
  have hupper := gt_mem_nhds (Int.lt_floor_add_one x)
  rcases (Int.floor_le x).eq_or_lt with heq | hlt
  · have hbelow : (⌊x⌋ : ℝ) - 1 < x := by linarith
    filter_upwards [lt_mem_nhds hbelow, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ - 1 ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hy₁.le)
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    unfold gridCellIdx
    by_cases h : max lo (min (hi - 1) ⌊y⌋) = max lo (min (hi - 1) ⌊x⌋)
    · exact Or.inl h
    · have hx : max lo (min (hi - 1) ⌊x⌋) = ⌊x⌋ := by omega
      exact Or.inr ⟨by omega, by rw [hx]; exact heq.symm⟩
  · filter_upwards [lt_mem_nhds hlt, hupper] with y hy₁ hy₂
    have h₁ : ⌊x⌋ ≤ ⌊y⌋ := Int.le_floor.mpr hy₁.le
    have h₂ : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_le_iff.mpr hy₂
    exact Or.inl (by simp [gridCellIdx, h₂.antisymm h₁])

private theorem gridCellIdx_eventually_plane (lo hi : ℤ) (p : Fin 2 → ℝ) :
    ∀ᶠ z in 𝓝 p, ∀ i, gridCellIdx lo hi (z i) = gridCellIdx lo hi (p i) ∨
      (gridCellIdx lo hi (z i) + 1 = gridCellIdx lo hi (p i) ∧
        p i = (gridCellIdx lo hi (p i) : ℝ)) := by
  apply Filter.eventually_all.mpr
  intro i
  exact (continuous_apply i).continuousAt (gridCellIdx_eventually lo hi (p i))

end ConstrSOSP

namespace ConstrSOSP
open Filter
open scoped Topology

section

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem grid_hasFDerivAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (D : E →L[ℝ] F) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hd : ∀ i ∈ I, HasFDerivAt (patch i) D x) :
    HasFDerivAt (fun y => patch (tag y) y) D x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I,
      ‖patch i y - patch i x - D (y - x)‖ ≤ c * ‖y - x‖ :=
    (eventually_all_finset I).2 fun i hi => Asymptotics.isLittleO_iff.mp (hd i hi).isLittleO hc
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem grid_continuousAt_of_pieces (tag : E → ι) (patch : ι → E → F)
    (x : E) (I : Finset ι) (hloc : ∀ᶠ y in 𝓝 x, tag y ∈ I)
    (hval : ∀ i ∈ I, patch i x = patch (tag x) x)
    (hcont : ∀ i ∈ I, ContinuousAt (patch i) x) :
    ContinuousAt (fun y => patch (tag y) y) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, dist (patch i y) (patch i x) < ε :=
    (eventually_all_finset I).2 fun i hi => Metric.tendsto_nhds.mp (hcont i hi) ε hε
  filter_upwards [hloc, hb] with y hy hy'
  simpa only [hval (tag y) hy] using hy' (tag y) hy

theorem grid_contDiff_two_of_pieces (tag : E → ι) (patch : ι → E → F)
    (hs : ∀ i, ContDiff ℝ 2 (patch i))
    (hglue : ∀ x, ∃ I : Finset ι, (∀ᶠ y in 𝓝 x, tag y ∈ I) ∧ ∀ i ∈ I,
      patch i x = patch (tag x) x ∧
      fderiv ℝ (patch i) x = fderiv ℝ (patch (tag x)) x ∧
      fderiv ℝ (fderiv ℝ (patch i)) x = fderiv ℝ (fderiv ℝ (patch (tag x))) x) :
    ContDiff ℝ 2 (fun x => patch (tag x) x) := by
  let D := fun i => fderiv ℝ (patch i)
  let H := fun i => fderiv ℝ (D i)
  have hs' (i : ι) : ContDiff ℝ 1 (D i) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (hs i) |>.2.2
  have hf (x : E) : HasFDerivAt (fun y => patch (tag y) y) (D (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag patch x I _ hloc (fun i hi => (ha i hi).1) ?_
    intro i hi
    rw [show D (tag x) x = fderiv ℝ (patch i) x from (ha i hi).2.1.symm]
    exact ((hs i).differentiable (by norm_num) x).hasFDerivAt
  have hd (x : E) : HasFDerivAt (fun y => D (tag y) y) (H (tag x) x) x := by
    obtain ⟨I, hloc, ha⟩ := hglue x
    refine grid_hasFDerivAt_of_pieces tag D x I _ hloc (fun i hi => (ha i hi).2.1) ?_
    intro i hi
    rw [show H (tag x) x = fderiv ℝ (D i) x from (ha i hi).2.2.symm]
    exact ((hs' i).differentiable (by norm_num) x).hasFDerivAt
  have hH : Continuous (fun y => H (tag y) y) := by
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨I, hloc, ha⟩ := hglue x
    exact grid_continuousAt_of_pieces tag H x I hloc (fun i hi => (ha i hi).2.2)
      (fun i _ => ((hs' i).continuous_fderiv (by norm_num)).continuousAt)
  refine (contDiff_succ_iff_fderiv (n := 1)).2
    ⟨fun x => (hf x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (fun x => patch (tag x) x) = (fun x => D (tag x) x) from
    funext fun x => (hf x).fderiv]
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩
  rwa [show fderiv ℝ (fun x => D (tag x) x) = (fun x => H (tag x) x) from
    funext fun x => (hd x).fderiv]

end
end ConstrSOSP

open Filter
open scoped Topology

namespace GridJoin

private abbrev Plane := Fin 2 → ℝ

private noncomputable def jet (p : Plane) (f : Plane → ℝ) :=
  (f p, fderiv ℝ f p, fderiv ℝ (fderiv ℝ f) p)

private theorem jet_eq {p : Plane} {f g : Plane → ℝ} :
    jet p f = jet p g ↔ f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p ∧
      fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p := by
  simp [jet]

private noncomputable def sides (k : ℤ) (t : ℝ) : Finset ℤ :=
  insert k (if t = (k : ℝ) then {k - 1} else ∅)

private theorem mem_sides {k n : ℤ} {t : ℝ} :
    n ∈ sides k t ↔ n = k ∨ (n + 1 = k ∧ t = (k : ℝ)) := by
  have pred_eq : n = k - 1 ↔ n + 1 = k := by omega
  by_cases ht : t = (k : ℝ) <;> simp [sides, ht, pred_eq]

private theorem local_tags
    (idx : ℝ → ℤ)
    (hi : ∀ t : ℝ, ∀ᶠ u in 𝓝 t, idx u = idx t ∨ (idx u + 1 = idx t ∧ t = (idx t : ℝ)))
    (patch : ℤ → ℤ → Plane → ℝ)
    (hvert : ∀ a b p, p 0 = ((a+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch (a+1) b))
    (hhoriz : ∀ a b p, p 1 = ((b+1 : ℤ) : ℝ) →
      jet p (patch a b) = jet p (patch a (b+1)))
    (p : Plane) :
    ∃ I : Finset (ℤ × ℤ), (∀ᶠ y in 𝓝 p, (idx (y 0), idx (y 1)) ∈ I) ∧
      ∀ i ∈ I, jet p (patch i.1 i.2) = jet p (patch (idx (p 0)) (idx (p 1))) := by
  let a := idx (p 0)
  let b := idx (p 1)
  refine ⟨(sides a (p 0)).product (sides b (p 1)), ?_, ?_⟩
  · have h0 := (continuous_apply (0 : Fin 2)).continuousAt (x := p)
    have h1 := (continuous_apply (1 : Fin 2)).continuousAt (x := p)
    filter_upwards [h0 (hi (p 0)), h1 (hi (p 1))] with y hy0 hy1
    exact Finset.mem_product.mpr ⟨mem_sides.mpr hy0, mem_sides.mpr hy1⟩
  · rintro ⟨k,l⟩ h
    obtain ⟨hk, hl⟩ := Finset.mem_product.mp h
    change k ∈ sides a (p 0) at hk
    change l ∈ sides b (p 1) at hl
    change jet p (patch k l) = jet p (patch a b)
    calc
      _ = jet p (patch a l) := by
        rcases mem_sides.mp hk with e | ⟨e, hx⟩
        · rw [e]
        · change k + 1 = a at e
          change p 0 = (a : ℝ) at hx
          rw [← e] at hx ⊢
          exact hvert k l p hx
      _ = _ := by
        rcases mem_sides.mp hl with e | ⟨e, hy⟩
        · rw [e]
        · change l + 1 = b at e
          change p 1 = (b : ℝ) at hy
          rw [← e] at hy ⊢
          exact hhoriz a l p hy

end GridJoin

open ConstrSOSP

private theorem smooth_cell_interp (val : ℤ → ℤ → ℝ) (grad : ℤ → ℤ → Fin 2 → ℝ) (lo hi : ℤ) :
    ContDiff ℝ 2 (cellInterp val grad lo hi) := by
  let idx := gridCellIdx lo hi
  let patch := GridEdge.patch val grad
  let tag := fun p : Fin 2 → ℝ => (idx (p 0), idx (p 1))
  change ContDiff ℝ 2 (fun p => patch (tag p).1 (tag p).2 p)
  apply grid_contDiff_two_of_pieces tag (fun i => patch i.1 i.2)
  · exact fun i => GridEdge.patch_smooth val grad i.1 i.2
  · intro p
    obtain ⟨I, hI, hmatch⟩ := GridJoin.local_tags idx (gridCellIdx_eventually lo hi) patch
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.vertical val grad a b z hz))
      (fun a b z hz => GridJoin.jet_eq.mpr (GridEdge.horizontal val grad a b z hz)) p
    exact ⟨I, hI, fun i hi' => GridJoin.jet_eq.mp (hmatch i hi')⟩

open Polynomial
namespace Grid54
open ConstrSOSP
inductive B where | b0 | b1 | w0 | w1 | q | one

private noncomputable def P : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: l => C (c : ℝ) + X * P l

private def coeff : B → ℕ → List ℤ
  | .b0, 0 => [1, 0, 0, -10, 15, -6]
  | .b0, 1 => [0, 0, -30, 60, -30]
  | .b0, 2 => [0, -60, 180, -120]
  | .b0, 3 => [-60, 360, -360]
  | .b1, 0 => [0, 0, 0, 10, -15, 6]
  | .b1, 1 => [0, 0, 30, -60, 30]
  | .b1, 2 => [0, 60, -180, 120]
  | .b1, 3 => [60, -360, 360]
  | .w0, 0 => [0, 1, 0, -6, 8, -3]
  | .w0, 1 => [1, 0, -18, 32, -15]
  | .w0, 2 => [0, -36, 96, -60]
  | .w0, 3 => [-36, 192, -180]
  | .w1, 0 => [0, 0, 0, -4, 7, -3]
  | .w1, 1 => [0, 0, -12, 28, -15]
  | .w1, 2 => [0, -24, 84, -60]
  | .w1, 3 => [-24, 168, -180]
  | .q, 0 => [0, 0, 1, -2, 1]
  | .q, 1 => [0, 2, -6, 4]
  | .q, 2 => [2, -12, 12]
  | .q, 3 => [-12, 24]
  | .one, 0 => [1]
  | .one, 1 => []
  | .one, 2 => []
  | .one, 3 => []
  | _, _ => []

noncomputable def v (b : B) (k : ℕ) (t : ℝ) : ℝ := (P (coeff b k)).eval t

private theorem derP (b : B) (k : ℕ) (hk : k < 3) :
    derivative (P (coeff b k)) = P (coeff b (k+1)) := by
  interval_cases k <;> cases b <;> norm_num [coeff, P, derivative_add, derivative_mul, C_ofNat] <;> ring

theorem derV (b : B) (k : ℕ) (hk : k < 3) (t : ℝ) :
    HasDerivAt (v b k) (v b (k+1) t) t := by
  unfold v
  rw [← derP b k hk]
  exact Polynomial.hasDerivAt _ _

private def radius : List ℤ → ℝ
  | [] => 0
  | c :: l => |(c : ℝ)| + radius l

private theorem boundP (l : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |(P l).eval t| ≤ radius l := by
  induction l with
  | nil => simp [P, radius]
  | cons c l ih =>
    simp only [P, eval_add, eval_C, eval_mul, eval_X, radius]
    apply (abs_add_le _ _).trans
    gcongr
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

def K : ℕ → ℝ | 0 => 32 | 1 => 120 | 2 => 360 | 3 => 780 | _ => 0

theorem boundV (b : B) (k : ℕ) (hk : k ≤ 3) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    |v b k t| ≤ K k := by
  apply (boundP (coeff b k) (by simpa [abs_of_nonneg ht.1] using ht.2)).trans
  interval_cases k <;> cases b <;> norm_num [coeff, radius, K]

def bb (i : Fin 2) := if i=0 then B.b0 else B.b1
def ww (i : Fin 2) := if i=0 then B.w0 else B.w1

noncomputable def J (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (x y : ℝ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
      (z i j * v (bb i) r x * v (bb j) s y
        + g i j * v (ww i) r x * v (bb j) s y
        + h i j * v (bb i) r x * v (ww j) s y)) +
      (-1/4) * (v .q r x * v .one s y + v .one r x * v .q s y)

theorem Jbase (z g h : Fin 2 → Fin 2 → ℝ) (x y : ℝ) :
    J z g h 0 0 x y = fsigma (-1/2) z g h x y := by
  simp [J, fsigma, v, P, coeff, bb, ww, Fin.sum_univ_two]
  ring

theorem Jdx (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (hr : r < 3) (x y : ℝ) :
    HasDerivAt (fun t => J z g h r s t y) (J z g h (r+1) s x y) x := by
  unfold J
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).add ?_
  · exact ((((derV _ _ hr _).const_mul _).mul_const _).add
       (((derV _ _ hr _).const_mul _).mul_const _)).add
       (((derV _ _ hr _).const_mul _).mul_const _)
  · exact (((derV _ _ hr _).mul_const _).add ((derV _ _ hr _).mul_const _)).const_mul _

theorem Jdy (z g h : Fin 2 → Fin 2 → ℝ) (r s : ℕ) (hs : s < 3) (x y : ℝ) :
    HasDerivAt (fun t => J z g h r s x t) (J z g h r (s+1) x y) y := by
  unfold J
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).add ?_
  · exact ((((derV _ _ hs _).const_mul _).add ((derV _ _ hs _).const_mul _))).add
       ((derV _ _ hs _).const_mul _)
  · exact (((derV _ _ hs _).const_mul _).add ((derV _ _ hs _).const_mul _)).const_mul _

end Grid54

namespace Grid54
open ConstrSOSP

noncomputable def scale (k : ℕ) : ℝ :=
  match k with | 1 => 2^69 | 2 => 2^71 | _ => 2^73

private theorem four (f : Fin 2 → Fin 2 → ℝ) (B : ℝ) (hf : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ 4*B := by
  calc
    _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, B := Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hf i j)
    _ = _ := by simp; ring

theorem Jbound {N : ℝ} (hN : 1 ≤ N) (z g h : Fin 2 → Fin 2 → ℝ)
    (hz : ∀ i j, |z i j| ≤ (10^16+3)*N)
    (hg : ∀ i j, |g i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1)
    (r s : ℕ) (ho : 1 ≤ r+s ∧ r+s ≤ 3) (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) :
    |J z g h r s x y| ≤ scale (r+s) * N := by
  have hr : r ≤ 3 := by omega
  have hs : s ≤ 3 := by omega
  have hx' := fun b => boundV b r hr x hx
  have hy' := fun b => boundV b s hs y hy
  have hk : 0 ≤ K r := (abs_nonneg _).trans (hx' B.b0)
  have term (a A : ℝ) (ha : |a| ≤ A) (u v' : B) :
      |a * v u r x * v v' s y| ≤ A * K r * K s := by
    simp only [abs_mul]
    have ha0 := (abs_nonneg _).trans ha
    exact mul_le_mul (mul_le_mul ha (hx' _) (abs_nonneg _) ha0) (hy' _) (abs_nonneg _) (mul_nonneg ha0 hk)
  have pair (u v' : B) : |v u r x * v v' s y| ≤ K r * K s := by
    simpa using term 1 1 (by norm_num) u v'
  unfold J
  apply (abs_add_le _ _).trans
  have ht := four (fun i j => z i j * v (bb i) r x * v (bb j) s y +
          g i j * v (ww i) r x * v (bb j) s y +
          h i j * v (bb i) r x * v (ww j) s y)
      (((10^16+3)*N+2)*K r*K s) (fun i j => by
    apply (abs_add_le _ _).trans
    have hab := abs_add_le (z i j * v (bb i) r x * v (bb j) s y)
      (g i j * v (ww i) r x * v (bb j) s y)
    linarith [term _ _ (hz i j) (bb i) (bb j), term _ _ (hg i j) (ww i) (bb j),
      term _ _ (hh i j) (bb i) (ww j)])
  have hc' := abs_add_le (v .q r x * v .one s y) (v .one r x * v .q s y)
  have hc : |(-1/4:ℝ)*(v .q r x * v .one s y + v .one r x * v .q s y)| ≤ K r*K s := by
    rw [abs_mul]
    norm_num
    linarith [pair B.q B.one, pair B.one B.q, mul_nonneg hk ((abs_nonneg _).trans (hy' B.one))]
  apply (add_le_add ht hc).trans
  interval_cases r <;> interval_cases s <;> norm_num [scale, K] at * <;> linarith

theorem Jlip {N : ℝ} (hN : 1 ≤ N) (z g h : Fin 2 → Fin 2 → ℝ)
    (hz : ∀ i j, |z i j| ≤ (10^16+3)*N)
    (hg : ∀ i j, |g i j| ≤ 1) (hh : ∀ i j, |h i j| ≤ 1) (r s : ℕ) (ho : r+s ≤ 2)
    (x y x' y' : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1) :
    |J z g h r s x y - J z g h r s x' y'| ≤ scale (r+s+1)*N*(|x-x'|+|y-y'|) := by
  have bx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖J z g h (r+1) s t y‖ ≤ scale (r+s+1)*N := by
    simpa only [Real.norm_eq_abs, show r+1+s = r+s+1 by omega] using
      (Jbound hN z g h hz hg hh (r+1) s (by omega) t y ht hy)
  have by' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖J z g h r (s+1) x' t‖ ≤ scale (r+s+1)*N := by
    simpa only [Real.norm_eq_abs, show r+(s+1) = r+s+1 by omega] using
      (Jbound hN z g h hz hg hh r (s+1) (by omega) x' t hx' ht)
  have hdx := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Jdx z g h r s (by omega) t y).hasDerivWithinAt) bx hx' hx
  have hdy := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Jdy z g h r s (by omega) x' t).hasDerivWithinAt) by' hy' hy
  simp only [Real.norm_eq_abs] at hdx hdy
  have hh := abs_sub_le (J z g h r s x y) (J z g h r s x' y) (J z g h r s x' y')
  rw [mul_add]
  linarith

end Grid54

open Set Filter
open scoped Topology
namespace Grid54
open ConstrSOSP

abbrev E := Fin 2 → ℝ
abbrev Vtab (V : ℤ → ℤ → ℝ) (a b : ℤ) (i j : Fin 2) := V (a+(i:ℕ)) (b+(j:ℕ))
abbrev Gtab (G : ℤ → ℤ → E) (a b : ℤ) (c i j : Fin 2) := G (a+(i:ℕ)) (b+(j:ℕ)) c
noncomputable def patch (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ) (r s : ℕ) (p : E) :=
  J (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s (p 0-a) (p 1-b)

@[local fun_prop] private theorem eval_smooth (P : Polynomial ℝ) : ContDiff ℝ 2 (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa using! hf.add hg
  | monomial n a => simpa using! contDiff_const.mul (contDiff_id.pow n)

private theorem patch_smooth (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ) (r s : ℕ) :
    ContDiff ℝ 2 (patch V G a b r s) := by
  unfold patch J v
  fun_prop

private theorem axis {F : E → ℝ} (p : E) (i : Fin 2) (x : ℝ)
    (h : DifferentiableAt ℝ F p) :
    gradVec F p i = deriv (fun t : ℝ => F (p + (t-x) • Pi.single i 1)) x := by
  let e : E := Pi.single i 1
  have hline : HasDerivAt (fun s : ℝ => p + (s-x) • e) e x := by
    simpa using ((((hasDerivAt_id x).sub_const x).smul_const e).const_add p)
  have hd : HasFDerivAt F (fderiv ℝ F p) (p + (x-x) • e) := by simpa using h.hasFDerivAt
  exact (hd.comp_hasDerivAt x hline).deriv.symm

def dx (i : Fin 2) : ℕ := if i=0 then 1 else 0
def dy (i : Fin 2) : ℕ := if i=0 then 0 else 1

theorem gradPatch (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (a b : ℤ)
    (r s : ℕ) (hr : r<3) (hs : s<3) (i : Fin 2) (p : E) :
    gradVec (patch V G a b r s) p i = patch V G a b (r+dx i) (s+dy i) p := by
  have hf := (patch_smooth V G a b r s).differentiable (by norm_num) p
  fin_cases i
  · change gradVec (patch V G a b r s) p 0 = _
    rw [axis p 0 (p 0-a) hf]
    have h := (Jdx (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s hr (p 0-a) (p 1-b)).deriv
    convert h using 1
    · congr 1
      funext t
      simp [patch]
      ring_nf
    · simp [patch, dx, dy]
  · change gradVec (patch V G a b r s) p 1 = _
    rw [axis p 1 (p 1-b) hf]
    have h := (Jdy (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1) r s hs (p 0-a) (p 1-b)).deriv
    convert h using 1
    · congr 1
      funext t
      simp [patch]
      ring_nf
    · simp [patch, dx, dy]

def tile (a b : ℤ) : Set E :=
  Set.pi Set.univ fun i => Set.Icc ((![a,b] i:ℤ):ℝ) (((![a,b] i:ℤ):ℝ)+1)

theorem inTile (a b : ℤ) (p : E) :
    p ∈ tile a b ↔ (a:ℝ) ≤ p 0 ∧ p 0 ≤ a+1 ∧ (b:ℝ) ≤ p 1 ∧ p 1 ≤ b+1 := by
  change (∀ i, i ∈ (Set.univ : Set (Fin 2)) → _ ≤ p i ∧ p i ≤ _) ↔ _
  simp [Fin.forall_fin_succ, and_assoc]

private theorem tileUD (a b : ℤ) : UniqueDiffOn ℝ (tile a b) := by
  apply UniqueDiffOn.pi
  intro i _
  exact uniqueDiffOn_Icc (by linarith)

private theorem restrict_grad (T : Set E) (hT : UniqueDiffOn ℝ T) (F Q : E → ℝ)
    (hf : Differentiable ℝ F) (hq : Differentiable ℝ Q) (he : T.EqOn F Q) (i : Fin 2) :
    T.EqOn (fun p => gradVec F p i) (fun p => gradVec Q p i) := by
  intro p hp
  have hD := (hT p hp).eq (hf p).hasFDerivAt.hasFDerivWithinAt
    ((hq p).hasFDerivAt.hasFDerivWithinAt.congr' he hp)
  exact DFunLike.congr_fun hD (Pi.single i 1)

theorem active0 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) :
    (tile a b).EqOn (cellInterp V G lo hi) (patch V G a b 0 0) := by
  let U : Set E := Set.pi Set.univ fun i => Set.Ioo ((![a,b] i : ℤ):ℝ) (((![a,b] i : ℤ):ℝ)+1)
  have he : U.EqOn (cellInterp V G lo hi) (patch V G a b 0 0) := by
    intro p hp
    have hx : (a:ℝ)<p 0 ∧ p 0 < a+1 := hp 0 (Set.mem_univ _)
    have hy : (b:ℝ)<p 1 ∧ p 1 < b+1 := hp 1 (Set.mem_univ _)
    have step (t : ℝ) (k : ℤ) (hk : lo ≤ k ∧ k < hi) (ht : (k:ℝ)<t ∧ t < k+1) :
        max lo (min (hi-1) ⌊t⌋) = k := by
      have he : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1.le,ht.2⟩
      omega
    unfold cellInterp patch
    rw [step _ _ ha hx, step _ _ hb hy, Jbase]
  have hcl : closure U = tile a b := by
    unfold U tile
    rw [closure_pi_set]
    congr 1
    funext i
    exact closure_Ioo (by linarith)
  rw [← hcl]
  exact he.closure hf.continuous (patch_smooth V G a b 0 0).continuous

theorem active1 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) (j : Fin 2) :
    (tile a b).EqOn (fun p => gradVec (cellInterp V G lo hi) p j) (patch V G a b (dx j) (dy j)) := by
  intro p hp
  have h := restrict_grad _ (tileUD a b) _ _ (hf.differentiable (by norm_num))
    ((patch_smooth V G a b 0 0).differentiable (by norm_num)) (active0 V G lo hi a b ha hb hf) j hp
  exact h.trans (by simpa using gradPatch V G a b 0 0 (by decide) (by decide) j p)

theorem active2 (V : ℤ → ℤ → ℝ) (G : ℤ → ℤ → E) (lo hi a b : ℤ)
    (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi)
    (hf : ContDiff ℝ 2 (cellInterp V G lo hi)) (i j : Fin 2) :
    (tile a b).EqOn (fun p => hessMat (cellInterp V G lo hi) p i j)
      (patch V G a b (dx j + dx i) (dy j + dy i)) := by
  intro p hp
  have hd : Differentiable ℝ (fun w => gradVec (cellInterp V G lo hi) w j) := by
    unfold gradVec
    exact ((hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).clm_apply (differentiable_const _)
  have h := restrict_grad _ (tileUD a b) _ _ hd
    ((patch_smooth V G a b (dx j) (dy j)).differentiable (by norm_num))
    (active1 V G lo hi a b ha hb hf j) i hp
  exact h.trans (gradPatch _ _ _ _ _ _ (by unfold dx; split <;> decide)
    (by unfold dy; split <;> decide) i p)
end Grid54

namespace ConstrSOSP.JGlue

private theorem lineOrdered (N : ℕ) (K : ℝ) (f : ℝ → ℝ)
    (hcell : ∀ (a : ℕ), a < N → ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ y → y ≤ (a : ℝ) + 1 →
      |f x - f y| ≤ K * (y-x))
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ N) :
    |f x-f y| ≤ K * (y-x) := by
  induction N generalizing x y with
  | zero =>
    norm_num at hy
    have e : x = y := by linarith
    simp [e]
  | succ n ih =>
    rw [Nat.cast_succ] at hy
    by_cases h : y ≤ n
    · exact ih (fun a ha => hcell a (by omega)) x y hx hxy h
    by_cases h' : (n : ℝ) ≤ x
    · exact hcell n (by omega) x y h' hxy hy
    have h₁ := ih (fun a ha => hcell a (by omega)) x n hx (by linarith) le_rfl
    have h₂ := hcell n (by omega) n y le_rfl (by linarith) hy
    calc
      |f x-f y| ≤ |f x-f n|+|f n-f y| := abs_sub_le _ _ _
      _ ≤ K * (n - x) + K * (y-n) := add_le_add h₁ h₂
      _ = K * (y-x) := by ring

private theorem line (N : ℕ) (K : ℝ) (f : ℝ → ℝ)
    (hcell : ∀ (a : ℕ), a < N → ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ y → y ≤ (a : ℝ) + 1 →
      |f x - f y| ≤ K * |x-y|)
    (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N) :
    |f x - f y| ≤ K * |x-y| := by
  have hc : ∀ (a : ℕ), a < N → ∀ x y : ℝ, (a : ℝ) ≤ x → x ≤ y → y ≤ (a : ℝ) + 1 →
      |f x - f y| ≤ K * (y-x) := by
    intro a ha x y hx hxy hy
    simpa [abs_of_nonpos (sub_nonpos.mpr hxy)] using hcell a ha x y hx hxy hy
  rcases le_total x y with h | h
  · simpa [abs_of_nonpos (sub_nonpos.mpr h)] using lineOrdered N K f hc x y hx.1 h hy.2
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    simpa [abs_of_nonpos (sub_nonpos.mpr h)] using lineOrdered N K f hc y x hy.1 h hx.2

private theorem tileCoord (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ N) :
    ∃ a : ℕ, a < N ∧ (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1 := by
  by_cases h : x < N
  · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr h, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
  · have he : x = N := by linarith [hx.2]
    subst x
    use N-1, by omega
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    constructor <;> linarith

abbrev Plane := Fin 2 → ℝ

def TileBound (N : ℕ) (K : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ (a b : ℕ), a < N → b < N → ∀ (z w : Plane),
    (a:ℝ) ≤ z 0 → z 0 ≤ (a:ℝ)+1 → (b:ℝ) ≤ z 1 → z 1 ≤ (b:ℝ)+1 →
    (a:ℝ) ≤ w 0 → w 0 ≤ (a:ℝ)+1 → (b:ℝ) ≤ w 1 → w 1 ≤ (b:ℝ)+1 →
    |f z-f w| ≤ K*(|z 0-w 0|+|z 1-w 1|)

theorem global (N : ℕ) (hN : 0 < N) (K : ℝ) (f : Plane → ℝ)
    (hcell : TileBound N K f) (z w : Plane)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ N) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ N) :
    |f z-f w| ≤ K*(|z 0-w 0|+|z 1-w 1|) := by
  obtain ⟨b, hb, hby, hby'⟩ := tileCoord N hN (z 1) (hz 1)
  obtain ⟨a, ha, hax, hax'⟩ := tileCoord N hN (w 0) (hw 0)
  have hX := line N K (fun x => f ![x,z 1]) (by
    intro k hk x y hx hxy hy
    simpa using hcell k b hk hb ![x,z 1] ![y,z 1] hx (hxy.trans hy)
      hby hby' (hx.trans hxy) hy hby hby') (z 0) (w 0) (hz 0) (hw 0)
  have hY := line N K (fun y => f ![w 0,y]) (by
    intro k hk x y hx hxy hy
    simpa using hcell a k ha hk ![w 0,x] ![w 0,y] hax hax' hx (hxy.trans hy)
      hax hax' (hx.trans hxy) hy) (z 1) (w 1) (hz 1) (hw 1)
  have hv (p : Plane) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  simp only [hv] at hX hY
  calc
    _ ≤ |f z-f ![w 0,z 1]|+|f ![w 0,z 1]-f w| := abs_sub_le _ _ _
    _ ≤ K*|z 0-w 0|+K*|z 1-w 1| := add_le_add hX hY
    _ = _ := by ring

def TileBoundInt (lo hi : ℤ) (K : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ a b : ℤ, lo ≤ a → a < hi → lo ≤ b → b < hi → ∀ (z w : Plane),
    (a:ℝ) ≤ z 0 → z 0 ≤ (a:ℝ)+1 → (b:ℝ) ≤ z 1 → z 1 ≤ (b:ℝ)+1 →
    (a:ℝ) ≤ w 0 → w 0 ≤ (a:ℝ)+1 → (b:ℝ) ≤ w 1 → w 1 ≤ (b:ℝ)+1 →
    |f z-f w| ≤ K*(|z 0-w 0|+|z 1-w 1|)

theorem globalInt (lo hi : ℤ) (h : lo < hi) (K : ℝ) (f : Plane → ℝ)
    (hc : TileBoundInt lo hi K f) (z w : Plane)
    (hz : ∀ i, (lo:ℝ) ≤ z i ∧ z i ≤ hi) (hw : ∀ i, (lo:ℝ) ≤ w i ∧ w i ≤ hi) :
    |f z-f w| ≤ K*(|z 0-w 0|+|z 1-w 1|) := by
  let N := (hi-lo).toNat
  have hn : (N : ℤ) = hi-lo := Int.toNat_of_nonneg (by omega)
  have hn' : (N : ℝ) = (hi:ℝ)-lo := by exact_mod_cast hn
  let shift (p : Plane) : Plane := fun i => p i + lo
  let back (p : Plane) : Plane := fun i => p i - lo
  have hcell : TileBound N K (f ∘ shift) := by
    intro a b ha hb z w z0 z0' z1 z1' w0 w0' w1 w1'
    have H := hc (lo+a) (lo+b) (by omega) (by omega) (by omega) (by omega) (shift z) (shift w)
    simp only [Int.cast_add, Int.cast_natCast, shift, add_sub_add_right_eq_sub] at H
    exact H (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hb (p : Plane) (hp : ∀ i, (lo:ℝ) ≤ p i ∧ p i ≤ hi) :
      ∀ i, 0 ≤ back p i ∧ back p i ≤ N := by
    intro i
    dsimp [back]
    obtain ⟨h₁,h₂⟩ := hp i
    constructor <;> linarith
  have H := global N (by omega) K (f ∘ shift) hcell (back z) (back w) (hb z hz) (hb w hw)
  simpa [shift,back,Function.comp_def] using H

private theorem coord_le_eucl (p : Plane) (i : Fin 2) : |p i| ≤ ApproxVI.euclNorm p := by
  rw [ApproxVI.euclNorm, Fin.sum_univ_two]
  fin_cases i <;> dsimp <;> apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2 <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

theorem manhattan_le (z w : Plane) : |z 0-w 0|+|z 1-w 1| ≤ 2*ApproxVI.euclNorm (z-w) := by
  have h0 := coord_le_eucl (z-w) 0
  have h1 := coord_le_eucl (z-w) 1
  simp only [Pi.sub_apply] at h0 h1
  linarith

theorem eucl_le_two (p : Plane) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |p i| ≤ M) :
    ApproxVI.euclNorm p ≤ 2*M := by
  rw [ApproxVI.euclNorm, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h₀ := pow_le_pow_left₀ (abs_nonneg (p 0)) (h 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg (p 1)) (h 1) 2
  rw [sq_abs] at h₀ h₁
  nlinarith [sq_nonneg M]

theorem frob_le_two (A : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i j, |A i j| ≤ M) : ParamSDPTraj.frob A ≤ 2*M := by
  simp only [ParamSDPTraj.frob, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hh (i j : Fin 2) : A i j ^ 2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (A i j)) (h i j) 2
  nlinarith [hh 0 0, hh 0 1, hh 1 0, hh 1 1]

theorem globalJets (lo hi : ℤ) (hh : lo < hi) (K₀ K₁ K₂ : ℝ)
    (h₀ : 0 ≤ K₀) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (f : Plane → ℝ) (g : Plane → Plane) (H : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (hf : TileBoundInt lo hi K₀ f)
    (hg : ∀ i, TileBoundInt lo hi K₁ (fun z => g z i))
    (hH : ∀ i j, TileBoundInt lo hi K₂ (fun z => H z i j))
    (z w : Plane) (hz : ∀ i, (lo:ℝ) ≤ z i ∧ z i ≤ hi) (hw : ∀ i, (lo:ℝ) ≤ w i ∧ w i ≤ hi) :
    |f z - f w| ≤ (2*K₀) * ApproxVI.euclNorm (z-w) ∧
    ApproxVI.euclNorm (g z-g w) ≤ (4*K₁)*ApproxVI.euclNorm (z-w) ∧
    ParamSDPTraj.frob (H z-H w) ≤ (4*K₂)*ApproxVI.euclNorm (z-w) := by
  have hs (K : ℝ) (hk : 0 ≤ K) (q : Plane → ℝ) (hq : TileBoundInt lo hi K q) :
      |q z-q w| ≤ K*(2*ApproxVI.euclNorm (z-w)) :=
    (globalInt lo hi hh K q hq z w hz hw).trans (mul_le_mul_of_nonneg_left (manhattan_le z w) hk)
  have hn : 0 ≤ ApproxVI.euclNorm (z-w) := Real.sqrt_nonneg _
  refine ⟨(hs K₀ h₀ f hf).trans_eq (by ring), ?_, ?_⟩
  · refine (eucl_le_two (g z-g w) (K₁*(2*ApproxVI.euclNorm (z-w))) (by positivity) ?_).trans_eq (by ring)
    intro i
    exact hs K₁ h₁ _ (hg i)
  · refine (frob_le_two (H z-H w) (K₂*(2*ApproxVI.euclNorm (z-w))) (by positivity) ?_).trans_eq (by ring)
    intro i j
    exact hs K₂ h₂ _ (hH i j)

end ConstrSOSP.JGlue

namespace Grid54
open ConstrSOSP

theorem allBounds (C : Circuit) (lo hi : ℤ) (hLH : lo < hi)
    (hlo : -(gridN C.n : ℤ) ≤ lo) (hhi : hi ≤ 2*(gridN C.n : ℤ))
    (hsmooth : ContDiff ℝ 2 (cellInterp (cornerVal C) (cornerGrad C) lo hi))
    (z w : E) (hz : ∀ i, (lo:ℝ) ≤ z i ∧ z i ≤ hi) (hw : ∀ i, (lo:ℝ) ≤ w i ∧ w i ≤ hi) :
    let f := cellInterp (cornerVal C) (cornerGrad C) lo hi
    |f z-f w| ≤ 2^70*(gridN C.n : ℝ)*ApproxVI.euclNorm (z-w) ∧
    ApproxVI.euclNorm (gradVec f z-gradVec f w) ≤ 2^73*(gridN C.n : ℝ)*ApproxVI.euclNorm (z-w) ∧
    ParamSDPTraj.frob (hessMat f z-hessMat f w) ≤ 2^75*(gridN C.n : ℝ)*ApproxVI.euclNorm (z-w) := by
  let N : ℝ := gridN C.n
  let V := cornerVal C
  let G := cornerGrad C
  let f := cellInterp V G lo hi
  have hN : 1 ≤ N := by
    change (1:ℝ) ≤ (gridN C.n:ℝ)
    exact_mod_cast (show 1 ≤ gridN C.n by unfold gridN; omega)
  have hV (a b : ℤ) (ha : lo ≤ a ∧ a < hi) (hb : lo ≤ b ∧ b < hi) (i j : Fin 2) :
      |Vtab V a b i j| ≤ (10^16+3)*N := by
    have hcoord (k : ℤ) (hk : lo ≤ k ∧ k < hi) (t : Fin 2) :
        -N ≤ (k+(t:ℕ):ℤ) ∧ ((k+(t:ℕ):ℤ):ℝ) ≤ 2*N := by
      have ht := t.isLt
      constructor
      · change -((gridN C.n:ℕ):ℝ) ≤ ((k+(t:ℕ):ℤ):ℝ)
        exact_mod_cast (show -(gridN C.n:ℤ) ≤ k+(t:ℕ) by omega)
      · change ((k+(t:ℕ):ℤ):ℝ) ≤ 2*((gridN C.n:ℕ):ℝ)
        exact_mod_cast (show k+(t:ℕ) ≤ 2*(gridN C.n:ℤ) by omega)
    have hA := hcoord a ha i
    have hB := hcoord b hb j
    unfold Vtab V cornerVal
    change |colourPhi N _ _ _| ≤ _
    cases gridColour C _ _ <;> simp only [colourPhi, abs_le] <;> constructor <;> linarith
  have hG (a b : ℤ) (k i j : Fin 2) : |Gtab G a b k i j| ≤ 1 := by
    unfold Gtab G cornerGrad
    cases gridArrow C _ _ <;> fin_cases k <;> norm_num [dirGrad]
  have bound (q : E → ℝ) (r s : ℕ) (ht : r+s ≤ 2)
      (hactive : ∀ a b : ℤ, (lo ≤ a ∧ a<hi) → (lo ≤ b ∧ b<hi) →
        (tile a b).EqOn q (patch V G a b r s)) :
      JGlue.TileBoundInt lo hi (scale (r+s+1)*N) q := by
    intro a b ha ha' hb hb' u v h0 h0' h1 h1' k0 k0' k1 k1'
    have he := hactive a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    rw [he ((inTile a b u).mpr ⟨h0,h0',h1,h1'⟩),he ((inTile a b v).mpr ⟨k0,k0',k1,k1'⟩)]
    unfold patch
    have H := Jlip hN (Vtab V a b) (Gtab G a b 0) (Gtab G a b 1)
      (hV a b ⟨ha,ha'⟩ ⟨hb,hb'⟩) (hG a b 0) (hG a b 1) r s ht
      (u 0-a) (u 1-b) (v 0-a) (v 1-b)
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    simpa only [sub_sub_sub_cancel_right] using H
  have bf := bound f 0 0 (by decide) (fun a b ha hb => active0 V G lo hi a b ha hb hsmooth)
  have bg (j : Fin 2) : JGlue.TileBoundInt lo hi ((2:ℝ)^71*N) (fun p => gradVec f p j) := by
    have h := bound _ (dx j) (dy j) (by fin_cases j <;> decide)
      (fun a b ha hb => active1 V G lo hi a b ha hb hsmooth j)
    fin_cases j <;> exact h
  have bH (i j : Fin 2) : JGlue.TileBoundInt lo hi ((2:ℝ)^73*N) (fun p => hessMat f p i j) := by
    have h := bound _ (dx j+dx i) (dy j+dy i) (by fin_cases i <;> fin_cases j <;> decide)
      (fun a b ha hb => active2 V G lo hi a b ha hb hsmooth i j)
    fin_cases i <;> fin_cases j <;> exact h
  have hn : 0 ≤ N := by linarith
  have H := JGlue.globalJets lo hi hLH ((2:ℝ)^69*N) ((2:ℝ)^71*N) ((2:ℝ)^73*N)
    (by positivity) (by positivity) (by positivity) f (gradVec f) (hessMat f) bf bg bH z w hz hw
  dsimp only
  convert H using 1 <;> dsimp only [f,V,G,N] <;> norm_num1 <;> ring_nf

end Grid54


namespace ConstrSOSP

private theorem frameGeom_box (z : Fin 2 → ℝ) :
    z ∈ Poly boxA boxB ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  change (∀ j, boxA j ⬝ᵥ z ≤ boxB j) ↔ _
  simp [Fin.forall_fin_succ, dotProduct, Fin.sum_univ_two, boxA, boxB]
  tauto

private theorem frameGeom_grad (f : (Fin 2 → ℝ) → ℝ)
    (S k : ℝ) (a z : Fin 2 → ℝ) (i : Fin 2) :
    gradVec (fun x => f (S • x - a) / k) z i =
      S * gradVec f (S • z - a) i / k := by
  let h := fun x : Fin 2 → ℝ => f (x - a)
  let q := fun x : Fin 2 → ℝ => h (S • x)
  have he : (fun x : Fin 2 → ℝ => f (S • x - a) / k) = k⁻¹ • q := by
    ext x
    simp [q, h, div_eq_inv_mul]
  rw [he]
  unfold gradVec
  rw [fderiv_const_smul_field]
  change k⁻¹ * (fderiv ℝ (fun x : Fin 2 → ℝ => h (S • x)) z (Pi.single i 1)) = _
  rw [fderiv_comp_smul]
  change k⁻¹ * (S * (fderiv ℝ (fun x : Fin 2 → ℝ => f (x - a)) (S • z) (Pi.single i 1))) = _
  rw [fderiv_comp_sub]
  ring

end ConstrSOSP
namespace NormReg
open ConstrSOSP
abbrev E := Fin 2 → ℝ
private theorem grad_scaled (f : E → ℝ) (c : ℝ) (p : E) (i : Fin 2) :
    gradVec (fun v => c * f v) p i = c * gradVec f p i := by
  change fderiv ℝ (c • f) p _ = _
  rw [fderiv_const_smul_field]
  rfl

theorem hess_aff (f : E → ℝ) (S k : ℝ) (a z : E) (i j : Fin 2) :
    hessMat (fun x => f (S • x - a) / k) z i j =
    (S^2/k)*hessMat f (S • z - a) i j := by
  change gradVec (fun w => gradVec (fun x => f (S • x - a)/k) w j) z i = _
  simp_rw [frameGeom_grad]
  have he : (fun w : E => S * gradVec f (S • w-a) j/k) =
      (fun w : E => (S/k)*((fun v => gradVec f v j) (S • w-a)/1)) := by funext w; ring
  rw [he,grad_scaled,frameGeom_grad (fun w => gradVec f w j) S 1 a z i]
  change _ = (S^2/k)*gradVec (fun v => gradVec f v j) (S • z-a) i
  ring

theorem en_scale (s : ℝ) (hs : 0 ≤ s) (v : E) :
    ApproxVI.euclNorm (s • v) = s * ApproxVI.euclNorm v := by
  unfold ApproxVI.euclNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

theorem fr_scale (s : ℝ) (hs : 0 ≤ s) (v : Matrix (Fin 2) (Fin 2) ℝ) :
    ParamSDPTraj.frob (s • v) = s * ParamSDPTraj.frob v := by
  unfold ParamSDPTraj.frob
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

theorem normalized (C : Circuit)
    (smooth : ContDiff ℝ 2 (fFrame C))
    (raw : ∀ u v : E,
      (∀ j, -(frameM C.n:ℝ) ≤ u j ∧ u j ≤ (gridN C.n:ℝ)+frameM C.n) →
      (∀ j, -(frameM C.n:ℝ) ≤ v j ∧ v j ≤ (gridN C.n:ℝ)+frameM C.n) →
      |fFrame C u - fFrame C v| ≤ 2^70*(gridN C.n:ℝ)*ApproxVI.euclNorm (u-v) ∧
      ApproxVI.euclNorm (gradVec (fFrame C) u - gradVec (fFrame C) v) ≤ 2^73*(gridN C.n:ℝ)*ApproxVI.euclNorm (u-v) ∧
      ParamSDPTraj.frob (hessMat (fFrame C) u - hessMat (fFrame C) v) ≤ 2^75*(gridN C.n:ℝ)*ApproxVI.euclNorm (u-v)) :
    ContDiff ℝ 2 (Fnorm C) ∧
      ∀ z z' : E, z ∈ Poly boxA boxB → z' ∈ Poly boxA boxB →
        |Fnorm C z - Fnorm C z'| ≤ 5/(256*(gridN C.n:ℝ)^2) * ApproxVI.euclNorm (z-z') ∧
        ApproxVI.euclNorm (gradVec (Fnorm C) z - gradVec (Fnorm C) z') ≤
          25/(128*(gridN C.n:ℝ)) * ApproxVI.euclNorm (z-z') ∧
        ParamSDPTraj.frob (hessMat (Fnorm C) z - hessMat (Fnorm C) z') ≤ 125/128 * ApproxVI.euclNorm (z-z') := by
  let N : ℝ := gridN C.n
  let S : ℝ := frameS C.n
  let M : ℝ := frameM C.n
  let a : E := fun _ => M
  let k := (c0:ℝ)*N^4
  let u := fun p : E => S • p - a
  have hn : 0 < N := by dsimp [N,gridN]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hk : 0 < k := by dsimp [k,c0]; positivity
  have hSdef : S = N + 2*M := by simp [S,N,M,frameS]
  have hM : 8*M ≤ N := by
    dsimp [M,N]
    exact_mod_cast (show 8 * frameM C.n ≤ gridN C.n by unfold frameM; omega)
  have hSbd : S ≤ 5*N/4 := by linarith
  have him (p : E) (hp : p ∈ Poly boxA boxB) (i : Fin 2) :
      -(frameM C.n:ℝ) ≤ u p i ∧ u p i ≤ (gridN C.n:ℝ)+frameM C.n := by
    obtain ⟨h0,h1⟩ := (frameGeom_box p).mp hp i
    change -M ≤ S*p i-M ∧ S*p i-M ≤ N+M
    constructor <;> linarith [mul_nonneg hS h0,mul_le_mul_of_nonneg_left h1 hS]
  change ContDiff ℝ 2 (fun x => fFrame C (S • x-a)/k) ∧ _
  constructor
  · have hmap : ContDiff ℝ 2 (fun x : E => S • x - a) := by fun_prop
    exact (smooth.comp hmap).div_const k
  intro z v hz hv
  obtain ⟨hf,hg,hh⟩ := raw _ _ (him z hz) (him v hv)
  have hnrm : ApproxVI.euclNorm (u z-u v) = S*ApproxVI.euclNorm (z-v) := by
    rw [show u z-u v = S • (z-v) by dsimp [u]; rw [smul_sub]; abel]
    exact en_scale _ hS _
  rw [hnrm] at hf hg hh
  have gdiff : gradVec (Fnorm C) z-gradVec (Fnorm C) v =
      (S/k) • (gradVec (fFrame C) (u z)-gradVec (fFrame C) (u v)) := by
    ext i
    change gradVec (fun x => fFrame C (S • x-a)/k) z i - gradVec (fun x => fFrame C (S • x-a)/k) v i = (S/k)*_
    rw [frameGeom_grad,frameGeom_grad]
    change _ = (S/k)*(gradVec (fFrame C) (u z) i-gradVec (fFrame C) (u v) i)
    dsimp [u]; ring
  have hdiff : hessMat (Fnorm C) z-hessMat (Fnorm C) v =
      (S^2/k) • (hessMat (fFrame C) (u z)-hessMat (fFrame C) (u v)) := by
    ext i j
    change hessMat (fun x => fFrame C (S • x-a)/k) z i j - hessMat (fun x => fFrame C (S • x-a)/k) v i j = (S^2/k)*_
    rw [hess_aff,hess_aff]
    change _ = (S^2/k)*(hessMat (fFrame C) (u z) i j-hessMat (fFrame C) (u v) i j)
    dsimp [u]; ring
  rw [gdiff,hdiff,en_scale _ (div_nonneg hS hk.le),fr_scale _ (div_nonneg (sq_nonneg _) hk.le)]
  let D := ApproxVI.euclNorm (z-v)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have aux (t : ℕ) : S^t ≤ (5*N/4)^t := pow_le_pow_left₀ hS hSbd t
  have h1 := mul_le_mul_of_nonneg_right (aux 1) hD
  have h2 := mul_le_mul_of_nonneg_right (aux 2) hD
  have h3 := mul_le_mul_of_nonneg_right (aux 3) hD
  refine ⟨?_,?_,?_⟩
  · change |fFrame C (u z)/k-fFrame C (u v)/k| ≤ 5/(256*N^2)*D
    rw [← sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk]
    apply hf.trans
    change 2^70*N*(S*D) ≤ 5/(256*N^2)*D*k
    dsimp [k,c0]; field_simp; norm_num; linarith only [h1]
  · apply (mul_le_mul_of_nonneg_left hg (div_nonneg hS hk.le)).trans
    change S/k*(2^73*N*(S*D)) ≤ 25/(128*N)*D
    dsimp [k,c0]; field_simp; norm_num; linarith only [h2]
  · apply (mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg _) hk.le)).trans
    change S^2/k*(2^75*N*(S*D)) ≤ 125/128*D
    dsimp [k,c0]; field_simp; norm_num; linarith only [h3]
end NormReg

open ConstrSOSP in
theorem solution (C : Circuit) (_hC : C.WF) :
    ContDiff ℝ 2 (Fnorm C) ∧
      ∀ z z' : Fin 2 → ℝ, z ∈ Poly boxA boxB → z' ∈ Poly boxA boxB →
        |Fnorm C z - Fnorm C z'| ≤ 5 / (256 * (gridN C.n : ℝ) ^ 2) * ApproxVI.euclNorm (z - z') ∧
        ApproxVI.euclNorm (gradVec (Fnorm C) z - gradVec (Fnorm C) z') ≤
          25 / (128 * (gridN C.n : ℝ)) * ApproxVI.euclNorm (z - z') ∧
        ParamSDPTraj.frob (hessMat (Fnorm C) z - hessMat (Fnorm C) z') ≤ 125 / 128 * ApproxVI.euclNorm (z - z') := by
  apply NormReg.normalized C (smooth_cell_interp _ _ _ _)
  intro u v hu hv
  have hn : (0:ℤ) < gridN C.n := by unfold gridN; positivity
  have hm : (frameM C.n:ℤ) ≤ gridN C.n := by exact_mod_cast Nat.div_le_self (gridN C.n) 8
  apply Grid54.allBounds C (-(frameM C.n:ℤ)) ((gridN C.n:ℤ)+frameM C.n)
    (by omega) (by omega) (by omega) (smooth_cell_interp _ _ _ _) u v
  · simpa using hu
  · simpa using hv

#print axioms solution
