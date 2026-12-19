-- Prove2me | solution 1 for DerivativeChainContinuation.normalized_sixth_extend_prefix_eight
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:39:27.571414+00:00
-- url     : https://prove2.me/submissions/41b3e9db-52f1-423d-b019-1fdab7119817

import Mathlib
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
import Definitions.hex_a0.hex_85.Def_DerivativeChainContinuation_SixthPhysicalNormalization
import Definitions.hex_c6.hex_55.Def_DerivativeChainPrivate_SixthOcticErrorDerivative
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_e8.hex_bd.Thm_DerivativeChainContinuation_selected_sixth_octic_unit_interface
import Theorems.hex_a7.hex_ff.Thm_DerivativeChainContinuation_selected_sixth_unit_nonic_step
import Theorems.hex_ba.hex_d5.Thm_DerivativeChainContinuation_sixth_actual_rows_rescale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate





theorem sixth_prefix_radius_positive : 0<sixthPrefixRadius := by
  unfold sixthPrefixRadius
  positivity























end DerivativeChainContinuation

theorem solution (β : ℂ) (hR : 0≤β.re) (hI : 0<β.im) (f : Fin 8 → ℂ)
    (hfroot : ∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f i)=0)
    (hf0 : f 0=0) (hfr : Monotone (fun i => (f i).re)) (hfi : Monotone (fun i => (f i).im))
    (hfim : 0<(f 7).im) (hfX : 26/5<(f 7).re^2)
    (hfinv : β/f 7=(((91-3*Real.sqrt 429)/1360:ℝ):ℂ)*(f 7)^2-
      ((13/55-27*Real.sqrt 429/4840:ℝ):ℂ)+sixthOcticRemainder (f 7)/f 7) :
    ∃ g : Fin 9 → ℂ,
      (∀ i : Fin 8,g i.castSucc=f i) ∧
      (∀ i,(derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0) ∧
      g 0=0 ∧ Monotone (fun i => (g i).re) ∧ Monotone (fun i => (g i).im) ∧
      let v:=(sixthPhysicalScale:ℂ)*g 8
      let Γ:=sixthPhysicalParameter β
      0<v.im ∧ 7/10<v.re^2 ∧
      Γ/v=(sixth9Alpha 0:ℂ)*v^2-(sixth9Slope 0:ℂ)+sixth9Remainder 0 v/v ∧
      0<(sixth9Remainder 0 v).re/v.re ∧ (sixth9Remainder 0 v).re/v.re≤11/100 ∧
      (sixth9Remainder 0 v).im/v.im<0 ∧
      0≤(3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2 ∧
      (3*((sixth9Remainder 0 v).re/v.re)-(sixth9Remainder 0 v).im/v.im)/2≤39/200 ∧
      7/10≤v.re^2-3*v.im^2 := by
  have hfn : 0≤(f 7).re := by
    have hh:=hfr (show (0:Fin 8)≤7 by decide)
    simpa only [hf0,Complex.zero_re] using hh
  have hfpos : 0<(f 7).re := by nlinarith
  have hactual : (derivative^[10] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (f 7)=0 := hfroot 7
  obtain ⟨hΓR,hΓI,hvx,hvy,hvX,hvroot,hvgraph,hvApos,hvA,hvB,hvCpos,hvC,hvW⟩:=
    selected_sixth_octic_unit_interface β (f 7) hR hI hfpos hfim (by linarith) hactual hfinv
  let c:=sixthPhysicalScale
  let r:=sixthPrefixRadius
  let Γ:=sixthPhysicalParameter β
  let v₈:=(c:ℂ)*f 7
  have hr : 0<r := sixth_prefix_radius_positive
  have hrc : r*c=1 := by dsimp [r,c,sixthPhysicalScale]; field_simp [sixth_prefix_radius_positive.ne']
  have hcr : (c:ℂ)*(r:ℂ)=1 := by exact_mod_cast (by nlinarith [hrc] : c*r=1)
  have hgraph8 : Γ/v₈=(sixthUnitOcticAlpha:ℂ)*v₈^2-(sixthUnitOcticSlope:ℂ)+
      (((16*c:ℝ):ℂ)*sixthOcticRemainder (f 7))/v₈ := hvgraph
  obtain ⟨v₉,hv₉root,h₈₉r,h₈₉i,h₉i,h₉X,h₉graph,h₉Apos,h₉A,h₉B,h₉Cpos,h₉C,h₉W⟩:=
    selected_sixth_unit_nonic_step Γ v₈ (((16*c:ℝ):ℂ)*sixthOcticRemainder (f 7))
      hΓR hΓI hvx hvy (by linarith) hvroot hgraph8 hvA hvB hvC (by linarith)
  let w₉:=(r:ℂ)*v₉
  have hw₉root : (derivative^[9] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₉=0 :=
    (sixth_actual_rows_rescale β v₉ 9).mpr hv₉root
  have h₈₉r' : (f 7).re≤w₉.re := by
    have hvre : v₈.re=c*(f 7).re := by simp [v₈,Complex.mul_re]
    calc
      _=r*(c*(f 7).re) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₉.re := mul_le_mul_of_nonneg_left (by simpa only [hvre] using h₈₉r) hr.le
      _=w₉.re := by simp [w₉,Complex.mul_re]
  have h₈₉i' : (f 7).im≤w₉.im := by
    have hvim : v₈.im=c*(f 7).im := by simp [v₈,Complex.mul_im]
    calc
      _=r*(c*(f 7).im) := by rw [←mul_assoc,hrc,one_mul]
      _≤r*v₉.im := mul_le_mul_of_nonneg_left (by simpa only [hvim] using h₈₉i) hr.le
      _=w₉.im := by simp [w₉,Complex.mul_im]
  let g : Fin 9 → ℂ:=Fin.snoc f w₉
  have hgend : (sixthPhysicalScale:ℂ)*g 8=v₉ := by
    change (c:ℂ)*w₉=v₉
    dsimp only [w₉]
    rw [←mul_assoc,hcr,one_mul]
  have hgroot (i : Fin 9) :
      (derivative^[18-(i.val+1)] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval (g i)=0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (derivative^[9] ((X^3-C (17/2)*X-136*C β)^6 : Polynomial ℂ)).eval w₉=0
      exact hw₉root
    · simpa only [g,Fin.snoc_castSucc,Fin.val_castSucc] using hfroot j
  have hgr : Monotone (fun i => (g i).re) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).re≤(f 1).re; exact hfr (by decide)
    · change (f 1).re≤(f 2).re; exact hfr (by decide)
    · change (f 2).re≤(f 3).re; exact hfr (by decide)
    · change (f 3).re≤(f 4).re; exact hfr (by decide)
    · change (f 4).re≤(f 5).re; exact hfr (by decide)
    · change (f 5).re≤(f 6).re; exact hfr (by decide)
    · change (f 6).re≤(f 7).re; exact hfr (by decide)
    · change (f 7).re≤w₉.re; exact h₈₉r'
  have hgi : Monotone (fun i => (g i).im) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · change (f 0).im≤(f 1).im; exact hfi (by decide)
    · change (f 1).im≤(f 2).im; exact hfi (by decide)
    · change (f 2).im≤(f 3).im; exact hfi (by decide)
    · change (f 3).im≤(f 4).im; exact hfi (by decide)
    · change (f 4).im≤(f 5).im; exact hfi (by decide)
    · change (f 5).im≤(f 6).im; exact hfi (by decide)
    · change (f 6).im≤(f 7).im; exact hfi (by decide)
    · change (f 7).im≤w₉.im; exact h₈₉i'
  refine ⟨g,(fun i => by simp [g]),hgroot,?_,hgr,hgi,?_⟩
  · simpa [g] using hf0
  · dsimp only
    rw [hgend]
    exact ⟨h₉i,h₉X,h₉graph,h₉Apos,h₉A,h₉B,h₉Cpos,h₉C,h₉W⟩
