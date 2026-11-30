-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_Mper
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:06:37.022986+00:00
-- url     : https://prove2.me/submissions/5a4cbf04-62b0-4119-ab72-3f54d1df5dfb

import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
open MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped ENNReal Function

namespace Aux
variable {D : D7} {N N' : ℕ}
theorem hf_cont_left (T : Tor D) (w : VC D N N') : Continuous fun z : VC D N N' => Hf D T z w := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  refine Continuous.div_const (continuous_finsetSum _ (fun t _ => continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => ?_)))) _
  have hc : Continuous fun z : VC D N N' => z t i j := by fun_prop
  exact hc.mul continuous_const

theorem u_cont (T : Tor D) {G : VC D N N' → ℂ} (hG : Continuous G) (x : VC D N N') : Continuous (U D T x G) := by
  unfold Formalism.MainNotions.TaylorLogMetric.U
  refine (hG.comp (continuous_id.add continuous_const)).mul (Complex.continuous_exp.comp ?_)
  exact (continuous_const.mul (hf_cont_left T x)).sub continuous_const

theorem hf_add_left (T : Tor D) (a b w : VC D N N') : Hf D T (a + b) w = Hf D T a w + Hf D T b w := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

theorem hf_sym (T : Tor D) (a b : VC D N N') : Hf D T b a = starRingEnd ℂ (Hf D T a b) := by
  unfold Formalism.MainNotions.TaylorLogMetric.Hf
  rw [map_div₀, Complex.conj_ofReal]
  congr 1
  simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]

theorem exp_mc (w : ℂ) : Complex.exp w * starRingEnd ℂ (Complex.exp w) = ((Real.exp (2 * w.re) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.add_conj, ← Complex.ofReal_exp]

theorem hf_re_add (T : Tor D) (z y : VC D N N') :
    (Hf D T (z + y) (z + y)).re = (Hf D T z z).re + 2 * (Hf D T z y).re + (Hf D T y y).re := by
  have r : ∀ a b c : VC D N N', Hf D T a (b + c) = Hf D T a b + Hf D T a c := by
    intro a b c
    rw [hf_sym T (b + c) a, hf_add_left, map_add, ← hf_sym, ← hf_sym]
  rw [hf_add_left, r, r, hf_sym T z y]
  simp only [Complex.add_re, Complex.conj_re]
  ring
end Aux
namespace Aux
variable {D : D7} {N N' : ℕ}
theorem hf_add_right (T : Tor D) (a b c : VC D N N') : Hf D T a (b + c) = Hf D T a b + Hf D T a c := by
  rw [hf_sym T (b + c) a, hf_add_left, map_add, ← hf_sym, ← hf_sym]
theorem hf_zero_left (T : Tor D) (w : VC D N N') : Hf D T 0 w = 0 := by
  have h := hf_add_left T 0 0 w
  rw [add_zero] at h
  exact left_eq_add.1 h
theorem hf_zero_right (T : Tor D) (w : VC D N N') : Hf D T w 0 = 0 := by
  rw [hf_sym, hf_zero_left, map_zero]
theorem hf_neg_left (T : Tor D) (x y : VC D N N') : Hf D T (-x) y = -Hf D T x y := by
  have h := hf_add_left T x (-x) y
  rw [add_neg_cancel, hf_zero_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm
theorem hf_neg_right (T : Tor D) (x y : VC D N N') : Hf D T x (-y) = -Hf D T x y := by
  rw [hf_sym, hf_neg_left, map_neg, ← hf_sym]
theorem hf_self_im (T : Tor D) (x : VC D N N') : (Hf D T x x).im = 0 :=
  Complex.conj_eq_iff_im.1 (hf_sym T x x).symm

theorem u_comm (T : Tor D) (x y : VC D N N') (G : VC D N N' → ℂ) (z : VC D N N') :
    U D T y (U D T x G) z = ep T x y * U D T x (U D T y G) z := by
  unfold Formalism.MainNotions.TaylorLogMetric.U Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.ep
  rw [show z + x + y = z + y + x by abel]
  have key : Complex.exp (-(Real.pi : ℂ) * Hf D T (z + y) x - (Real.pi : ℂ) * Hf D T x x / 2)
        * Complex.exp (-(Real.pi : ℂ) * Hf D T z y - (Real.pi : ℂ) * Hf D T y y / 2)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Hf D T x y).im : ℂ))
        * (Complex.exp (-(Real.pi : ℂ) * Hf D T (z + x) y - (Real.pi : ℂ) * Hf D T y y / 2)
        * Complex.exp (-(Real.pi : ℂ) * Hf D T z x - (Real.pi : ℂ) * Hf D T x x / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hf_add_left, hf_add_left, hf_sym T x y]
    have h := Complex.sub_conj (Hf D T x y)
    push_cast at h
    linear_combination (Real.pi : ℂ) * h
  linear_combination (G (z + y + x)) * key

theorem u_smul (T : Tor D) (y : VC D N N') (c : ℂ) (G : VC D N N' → ℂ) (z : VC D N N') :
    U D T y (fun w => c * G w) z = c * U D T y G z := by
  unfold Formalism.MainNotions.TaylorLogMetric.U
  ring

theorem al_sq (T : Tor D) (y : VC D N N') : al D T y * al D T y = 1 := by
  unfold Formalism.MainNotions.TaylorLogMetric.al
  rw [← mul_zpow]; norm_num

theorem u_trm (T : Tor D) {La₁ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁)
    {y : VC D N N'} (hy : y ∈ La₁) (x : VC D N N') :
    U D T y (trm T G x) = fun z => (al D T y * ep T x y) * trm T G x z := by
  have hq : U D T y G = fun w => al D T y * G w := by
    funext w
    have h := hG.2 y hy w
    calc U D T y G w = (al D T y * al D T y) * U D T y G w := by rw [al_sq, one_mul]
      _ = al D T y * G w := by rw [mul_assoc, h]
  funext z
  show U D T y (fun w => al D T x * U D T x G w) z = al D T y * ep T x y * (al D T x * U D T x G z)
  rw [u_smul, u_comm, hq, u_smul]
  ring

theorem shift (T : Tor D) {La₁ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ} (hG : G ∈ ThSp D T La₁)
    {y : VC D N N'} (hy : y ∈ La₁) (x x' z : VC D N N') :
    crD T (trm T G x) (trm T G x') (z + y)
      = ep T x y * starRingEnd ℂ (ep T x' y) * crD T (trm T G x) (trm T G x') z := by
  have cu : ∀ (A B : VC D N N' → ℂ), crD T (U D T y A) (U D T y B) z = crD T A B (z + y) := by
    intro A B
    unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD Formalism.MainNotions.TaylorLogMetric.U
    rw [map_mul]
    set w : ℂ := -(Real.pi : ℂ) * Hf D T z y - (Real.pi : ℂ) * Hf D T y y / 2 with hw
    have e : A (z + y) * Complex.exp w * (starRingEnd ℂ (B (z + y)) * starRingEnd ℂ (Complex.exp w))
        = A (z + y) * starRingEnd ℂ (B (z + y)) * (Complex.exp w * starRingEnd ℂ (Complex.exp w)) := by ring
    rw [e, exp_mc, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    have hre : w.re = -Real.pi * (Hf D T z y).re - Real.pi * (Hf D T y y).re / 2 := by
      rw [hw]; simp [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re]
    rw [hre, hf_re_add]; ring
  rw [← cu, u_trm T hG hy, u_trm T hG hy]
  unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD
  simp only [map_mul]
  have ha : al D T y * starRingEnd ℂ (al D T y) = 1 := by
    have : starRingEnd ℂ (al D T y) = al D T y := by
      unfold Formalism.MainNotions.TaylorLogMetric.al
      rw [map_zpow₀, map_neg, map_one]
    rw [this, al_sq]
  linear_combination (ep T x y * starRingEnd ℂ (ep T x' y) * (trm T G x z) * (starRingEnd ℂ (trm T G x' z))
    * ((Real.exp (-Real.pi * (Hf D T z z).re) : ℝ) : ℂ)) * ha
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ}
    (hG : G ∈ ThSp D T La₁) (hZ : ∀ x ∈ La₂, ∀ y ∈ La₂, ∃ b : ℤ, (Hf D T x y).im = b)
    {x x' : VC D N N'} (hx : x ∈ La₂) (hx' : x' ∈ La₂) :
    ∀ m ∈ La₁ ⊓ La₂, ∀ z, crD T (trm T G x) (trm T G x') (z + m) =
      crD T (trm T G x) (trm T G x') z  := by
  intro m hm z
  rw [Aux.shift T hG hm.1]
  have one : ∀ a ∈ La₂, ep T a m = 1 := by
    intro a ha
    obtain ⟨b, hb⟩ := hZ a ha m hm.2
    unfold Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.ep
    rw [hb, Complex.ofReal_intCast, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I b
  rw [one x hx, one x' hx', map_one, one_mul, one_mul]

