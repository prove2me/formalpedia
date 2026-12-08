-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.movingConvolutionDeriv
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:48:55.167018+00:00
-- url     : https://prove2.me/submissions/0ca59fdf-7cf1-4ea4-b7ee-c8ffe12205b5

import Mathlib
import Theorems.hex_65.hex_87.Thm_OfflineStochMatch_Attenuation_leibniz_lower
import Theorems.hex_c9.hex_93.Thm_Noba2018_Periodic_Bridges_rightTangentExtension
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V f f' : ℝ → ℝ) (b x : ℝ) (hx : b < x)
    (hV : ContinuousOn V (Ici 0))
    (hd : ∀ t ≥ b, HasDerivAt f (f' t) t) (hcont : ContinuousOn f' (Ici b)) :
    HasDerivAt (fun y => ∫ z in (0 : ℝ)..(y-b), V z*f (y-z))
      (V (x-b)*f b + ∫ z in (0 : ℝ)..(x-b), V z*f' (x-z)) x := by
  obtain ⟨F,F',hEq,hF,hF'⟩ := Noba2018.Periodic.Bridges.rightTangentExtension f f' b hd hcont
  let A := fun z : ℝ => V (max 0 z)
  have hA : Continuous A :=
    hV.comp_continuous (continuous_const.max continuous_id)
      (fun z => mem_Ici.mpr (le_max_left 0 z))
  let g := fun u z : ℝ => A (-z) * F (b-u+z)
  let g' := fun u z : ℝ => -(A (-z) * F' (b-u+z))
  have hC : Continuous F := continuous_iff_continuousAt.2 (fun t => (hF t).continuousAt)
  have h1 : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
    (hA.comp continuous_snd.neg).mul (hC.comp ((continuous_const.sub continuous_fst).add continuous_snd))
  have h2 : Continuous (fun p : ℝ × ℝ => g' p.1 p.2) :=
    ((hA.comp continuous_snd.neg).mul
      (hF'.comp ((continuous_const.sub continuous_fst).add continuous_snd))).neg
  have h3 (u z : ℝ) : HasDerivAt (fun t => g t z) (g' u z) u := by
    have hInner := ((hasDerivAt_id u).const_sub b).add_const z
    have ht := ((hF (b-u+z)).comp u hInner).const_mul (A (-z))
    simpa [g,g',mul_neg] using ht
  have hh := OfflineStochMatch.Attenuation.leibniz_lower g g' 0 (b-x) h1 h2 h3
  have hc := hh.comp x ((hasDerivAt_id x).const_sub b)
  have hg (y : ℝ) (hy : b < y) :
      (∫ z in (b-y)..0, g (b-y) z) = ∫ s in (0 : ℝ)..(y-b), V s*f (y-s) := by
    let K := fun s : ℝ => A s*F (y-s)
    calc
      _ = ∫ z in (b-y)..0, K (-z) := by
        congr 1; funext z; simp [g,K] <;> ring_nf
      _ = ∫ s in (0 : ℝ)..(y-b), K s := by
        simpa [neg_sub] using (intervalIntegral.integral_comp_neg (f:=K) (a:=b-y) (b:=0))
      _ = _ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (sub_nonneg.mpr hy.le)]
        intro s hs
        have hs' : b ≤ y-s := by linarith [hs.2]
        simp [K,A,max_eq_right hs.1,(hEq _ hs').1]
  have hG' : (∫ z in (b-x)..0, g' (b-x) z) =
      -(∫ s in (0 : ℝ)..(x-b), V s*f' (x-s)) := by
    let K := fun s : ℝ => -(A s*F' (x-s))
    calc
      _ = ∫ z in (b-x)..0, K (-z) := by
        congr 1; funext z; simp [g',K] <;> ring_nf
      _ = ∫ s in (0 : ℝ)..(x-b), K s := by
        simpa [neg_sub] using (intervalIntegral.integral_comp_neg (f:=K) (a:=b-x) (b:=0))
      _ = _ := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (sub_nonneg.mpr hx.le)]
        intro s hs
        have hs' : b ≤ x-s := by linarith [hs.2]
        simp [K,A,max_eq_right hs.1,(hEq _ hs').2]
  have hg0 : g (b-x) (b-x) = V (x-b)*f b := by
    have hcalc : b-(b-x)+(b-x)=b := by ring
    simp [g,A,hcalc,neg_sub,max_eq_right (sub_nonneg.mpr hx.le),(hEq b le_rfl).1]
  have hCoef : (-g (b-x) (b-x) + ∫ z in (b-x)..0, g' (b-x) z) * (-1) =
      V (x-b)*f b + ∫ s in (0 : ℝ)..(x-b), V s*f' (x-s) := by
    rw [hg0,hG']; ring
  rw [hCoef] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (hg y hy).symm
