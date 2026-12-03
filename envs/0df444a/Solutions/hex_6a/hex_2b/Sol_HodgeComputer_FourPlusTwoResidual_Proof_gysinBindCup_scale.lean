-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_scale
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:54.204222+00:00
-- url     : https://prove2.me/submissions/2547dd64-3feb-4683-8052-295c45d19de5

import Definitions.hex_04.hex_8b.Def_HodgeComputerFPT_GysinBindCup_Part12

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma wt5_compat (s : Fin 5) : FptCechOmegaLift.wt5 s = wt5 s := by
  fin_cases s <;> rfl

private lemma wt5_le_two (s : Fin 5) : wt5 s ≤ 2 := by
  fin_cases s <;> decide

private lemma isUnit_scale_inv_cup {A : Type*} [CommRing A] {a : A} (ua : IsUnit a)
    (L : Aˣ) (m : ℕ) (u' : IsUnit (L.1 ^ m * a)) :
    u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := by
  have hL : L.1 ^ m * (L⁻¹.1) ^ m = 1 := by rw [← mul_pow, L.mul_inv, one_pow]
  have h1 : (L⁻¹.1) ^ m * ua.unit⁻¹.1 * (L.1 ^ m * a) = 1 := by
    calc (L⁻¹.1) ^ m * ua.unit⁻¹.1 * (L.1 ^ m * a)
        = (L.1 ^ m * (L⁻¹.1) ^ m) * (ua.unit⁻¹.1 * a) := by ring
      _ = 1 * 1 := by rw [hL, ua.val_inv_mul]
      _ = 1 := one_mul 1
  exact u'.mul_right_cancel (u'.val_inv_mul.trans h1.symm)

private lemma covT_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (m : ℕ) (x xt f4t : A) :
    covT (K := L) (u.1 ^ 4 * f4) u4' (m : ℤ) (u.1 ^ m * x) (u.1 ^ m * xt) (u.1 ^ 4 * f4t) =
      u.1 ^ m * covT (K := L) f4 u4 (m : ℤ) x xt f4t := by
  dsimp only [covT]
  rw [isUnit_scale_inv_cup u4 u 4 u4', Algebra.smul_def, Algebra.smul_def]
  have hu : u.1 ^ 4 * (u⁻¹.1) ^ 4 = 1 := by rw [← mul_pow, u.mul_inv, one_pow]
  rw [Int.cast_natCast]
  linear_combination -(algebraMap L A ((m : L) / 4) * (u.1 ^ m * x * u4.unit⁻¹.1 * f4t)) * hu

private lemma covS_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (m : ℕ) (x : A) (xz f4z : Fin 5 → A) (s : Fin 5) (hm : wt5 s ≤ m) :
    covS (K := L) (u.1 ^ 4 * f4) u4' (m : ℤ) (u.1 ^ m * x)
        (fun r => u.1 ^ (m - wt5 r) * xz r) (fun r => u.1 ^ (4 - wt5 r) * f4z r) s =
      u.1 ^ (m - wt5 s) * covS (K := L) f4 u4 (m : ℤ) x xz f4z s := by
  dsimp only [covS]
  rw [isUnit_scale_inv_cup u4 u 4 u4', Algebra.smul_def, Algebra.smul_def, Int.cast_natCast]
  have hws : wt5 s ≤ 4 := le_trans (wt5_le_two s) (by decide)
  have hexp : m + (4 - wt5 s) = (m - wt5 s) + 4 := by omega
  have hpow : u.1 ^ m * u.1 ^ (4 - wt5 s) * (u⁻¹.1) ^ 4 = u.1 ^ (m - wt5 s) := by
    rw [← pow_add, hexp, pow_add, mul_assoc, ← mul_pow, u.mul_inv, one_pow, mul_one]
  linear_combination -(algebraMap L A ((m : L) / 4) * (x * u4.unit⁻¹.1 * f4z s)) * hpow

private lemma wedgeTS_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (a : ℕ) (x xt : A) (xz : Fin 5 → A)
    (b : ℕ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) (ha : wt5 s ≤ a) (hb : wt5 s ≤ b) :
    wedgeTS (K := L) (u.1 ^ 4 * f4) u4' (a : ℤ) (u.1 ^ a * x) (u.1 ^ a * xt)
        (fun r => u.1 ^ (a - wt5 r) * xz r)
        (b : ℤ) (u.1 ^ b * y) (u.1 ^ b * yt)
        (fun r => u.1 ^ (b - wt5 r) * yz r)
        (u.1 ^ 4 * f4t) (fun r => u.1 ^ (4 - wt5 r) * f4z r) s =
      u.1 ^ (a + b - wt5 s) * wedgeTS (K := L) f4 u4 (a : ℤ) x xt xz (b : ℤ) y yt yz f4t f4z s := by
  dsimp only [wedgeTS]
  rw [covT_scale u f4 u4 u4' a x xt f4t, covT_scale u f4 u4 u4' b y yt f4t,
    covS_scale u f4 u4 u4' a x xz f4z s ha, covS_scale u f4 u4 u4' b y yz f4z s hb]
  have h1 : a + (b - wt5 s) = a + b - wt5 s := by omega
  have h2 : b + (a - wt5 s) = a + b - wt5 s := by omega
  have hp1 : u.1 ^ a * u.1 ^ (b - wt5 s) = u.1 ^ (a + b - wt5 s) := by rw [← pow_add, h1]
  have hp2 : u.1 ^ b * u.1 ^ (a - wt5 s) = u.1 ^ (a + b - wt5 s) := by rw [← pow_add, h2]
  linear_combination
    (covT (K := L) f4 u4 (a : ℤ) x xt f4t * covS (K := L) f4 u4 (b : ℤ) y yz f4z s) * hp1 -
    (covT (K := L) f4 u4 (b : ℤ) y yt f4t * covS (K := L) f4 u4 (a : ℤ) x xz f4z s) * hp2

private lemma wt5_le_gysinWt (m : Fin 6) (s : Fin 5) : wt5 s ≤ gysinWt m := by
  fin_cases m <;> fin_cases s <;> decide

/-- Homogeneous scaling of `cGysinA` (weight `-wt5 s`): scaling `f m ↦ u^{w_m} f m`,
`ft m ↦ u^{w_m} ft m`, `fz m s ↦ u^{w_m - wt5 s} fz m s` multiplies `cGysinA` by `(u⁻¹)^{wt5 s}`. -/
lemma cGysinA_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
        (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) i j k s =
      (u⁻¹.1) ^ wt5 s * cGysinA (K := L) f ft fz i j k s := by
  have hunit : ∀ m : Fin 6, IsUnit (u.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (u.isUnit.pow (gysinWt m)).mul h⟩
  have hws2 : wt5 s ≤ 2 := wt5_le_two s
  have hws3 : wt5 s ≤ 3 := le_trans hws2 (by decide)
  have hws4 : wt5 s ≤ 4 := le_trans hws2 (by decide)
  have hpow_cancel : ∀ n : ℕ, wt5 s ≤ n →
      u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ n = (u⁻¹.1) ^ wt5 s := fun n hn => by
    calc u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ n
        = u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ ((n - wt5 s) + wt5 s) := by rw [Nat.sub_add_cancel hn]
      _ = (u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ (n - wt5 s)) * (u⁻¹.1) ^ wt5 s := by rw [pow_add, mul_assoc]
      _ = (u⁻¹.1) ^ wt5 s := by rw [← mul_pow, u.mul_inv, one_pow, one_mul]
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u1 : IsUnit (f' 1)) (u3 : IsUnit (f' 3))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u1' : IsUnit (u.1 ^ gysinWt 1 * f' 1))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA013 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u1' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA013 (K := L) f' ft' fz' u0 u1 u3 s := by
    intro f' ft' fz' u0 u1 u3 u0' u1' u3'
    dsimp only [rawCA013]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    change u0'.unit⁻¹.1 * u1'.unit⁻¹.1 * _ = _
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u1 u (gysinWt 1) u1']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h5 := hpow_cancel 5 (le_trans hws4 (by decide))
    have hmul : (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 3 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact h5
    change ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * _ = _
    linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * hmul
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u2 : IsUnit (f' 2)) (u3 : IsUnit (f' 3))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u2' : IsUnit (u.1 ^ gysinWt 2 * f' 2))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA023 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u2' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA023 (K := L) f' ft' fz' u0 u2 u3 s := by
    intro f' ft' fz' u0 u2 u3 u0' u2' u3'
    dsimp only [rawCA023]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u2 u (gysinWt 2) u2',
      isUnit_scale_inv_cup u3 u (gysinWt 3) u3']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h8 : u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 3 + (5 - wt5 s) = 8 - wt5 s := by omega
      calc u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s)
          = (u.1 ^ 3 * u.1 ^ (5 - wt5 s)) * ((u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (8 - wt5 s) * (u⁻¹.1) ^ 8 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 8 (by omega)
    change -(u.1 ^ 3 * f' 5 * ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 2 * u2.unit⁻¹.1) *
        ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1)) * _ = _
    linear_combination -(f' 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * h8
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u1 : IsUnit (f' 1)) (u2 : IsUnit (f' 2)) (u3 : IsUnit (f' 3))
      (u1' : IsUnit (u.1 ^ gysinWt 1 * f' 1)) (u2' : IsUnit (u.1 ^ gysinWt 2 * f' 2))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA123 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u1' u2' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA123 (K := L) f' ft' fz' u1 u2 u3 s := by
    intro f' ft' fz' u1 u2 u3 u1' u2' u3'
    dsimp only [rawCA123]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    rw [isUnit_scale_inv_cup u1 u (gysinWt 1) u1', isUnit_scale_inv_cup u2 u (gysinWt 2) u2',
      isUnit_scale_inv_cup u3 u (gysinWt 3) u3']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h9 : u.1 ^ 4 * (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 4 + (5 - wt5 s) = 9 - wt5 s := by omega
      calc u.1 ^ 4 * (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s)
          = (u.1 ^ 4 * u.1 ^ (5 - wt5 s)) * ((u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (9 - wt5 s) * (u⁻¹.1) ^ 9 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 9 (by omega)
    change (u.1 ^ 4 * f' 4 * ((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * ((u⁻¹.1) ^ 2 * u2.unit⁻¹.1) *
        ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1)) * _ = _
    linear_combination (f' 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * h9
  have hraw134 : ∀ (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4))
      (u1' : IsUnit (u.1 ^ gysinWt 1 * f 1)) (u3' : IsUnit (u.1 ^ gysinWt 3 * f 3))
      (u4' : IsUnit (u.1 ^ gysinWt 4 * f 4)),
      rawCA134 (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) u1' u3' u4' s =
        (u⁻¹.1) ^ wt5 s * rawCA134 (K := L) f ft fz u1 u3 u4 s := by
    intro u1 u3 u4 u1' u3' u4'
    dsimp only [rawCA134]
    have hw := wedgeTS_scale (L := L) u (f 4) u4 (by simpa [gysinWt] using u4')
      3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s hws3 hws4
    rw [isUnit_scale_inv_cup u1 u (gysinWt 1) u1', isUnit_scale_inv_cup u3 u (gysinWt 3) u3',
      Algebra.smul_def, Algebra.smul_def]
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f 4) u4' 3
          (u.1 ^ gysinWt 1 * f 1) (u.1 ^ gysinWt 1 * ft 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz 1 r) 4
          (u.1 ^ gysinWt 3 * f 3) (u.1 ^ gysinWt 3 * ft 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz 3 r)
          (u.1 ^ gysinWt 4 * ft 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz 4 r) s =
        u.1 ^ (7 - wt5 s) * wedgeTS (K := L) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4
          (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s := hw
    rw [hweq]
    have h7 : (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact hpow_cancel 7 (by omega)
    change algebraMap L A (-(1 / 2 : L)) * (((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * _) = _
    linear_combination (algebraMap L A (-(1 / 2 : L)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s)) * h7
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u3 : IsUnit (f' 3)) (u4 : IsUnit (f' 4))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3))
      (u4' : IsUnit (u.1 ^ gysinWt 4 * f' 4)),
      rawCA034 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u3' u4' s =
        (u⁻¹.1) ^ wt5 s * rawCA034 (K := L) f' ft' fz' u0 u3 u4 s := by
    intro f' ft' fz' u0 u3 u4 u0' u3' u4'
    dsimp only [rawCA034]
    have hw1 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      2 (f' 0) (ft' 0) (fz' 0) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s hws2 hws4
    have hw2 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      3 (f' 1) (ft' 1) (fz' 1) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s hws3 hws4
    have hw3 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      3 (f' 1) (ft' 1) (fz' 1) 3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s hws3 hws3
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u3 u (gysinWt 3) u3',
      isUnit_scale_inv_cup u4 u (gysinWt 4) u4', Algebra.smul_def, Algebra.smul_def]
    have hw1' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 4
          (u.1 ^ gysinWt 3 * f' 3) (u.1 ^ gysinWt 3 * ft' 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (6 - wt5 s) * wedgeTS (K := L) (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0) 4
          (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s := hw1
    have hw2' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r) 4
          (u.1 ^ gysinWt 3 * f' 3) (u.1 ^ gysinWt 3 * ft' 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (7 - wt5 s) * wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 4
          (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s := hw2
    have hw3' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r) 3
          (u.1 ^ gysinWt 5 * f' 5) (u.1 ^ gysinWt 5 * ft' 5)
          (fun r => u.1 ^ (gysinWt 5 - wt5 r) * fz' 5 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (6 - wt5 s) * wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 3
          (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s := hw3
    rw [hw1', hw2', hw3']
    have h6 : (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (6 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact hpow_cancel 6 (by omega)
    have h10 : u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 3 + (7 - wt5 s) = 10 - wt5 s := by omega
      calc u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s)
          = (u.1 ^ 3 * u.1 ^ (7 - wt5 s)) * ((u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (10 - wt5 s) * (u⁻¹.1) ^ 10 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 10 (by omega)
    change algebraMap L A (3 / 4 : L) * (((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * _) +
      u.1 ^ 3 * f' 5 * ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u4.unit⁻¹.1) * _ -
      ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u4.unit⁻¹.1) * _ = _
    linear_combination
      (algebraMap L A (3 / 4 : L) * u0.unit⁻¹.1 * u3.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s) * h6 +
      (f' 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s) * h10 -
      (u0.unit⁻¹.1 * u4.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s) * h6
  have hswap_f : swapF (fun m => u.1 ^ gysinWt m * f m) = fun m => u.1 ^ gysinWt m * swapF f m := by
    funext m; fin_cases m <;> rfl
  have hswap_ft : swapF (fun m => u.1 ^ gysinWt m * ft m) = fun m => u.1 ^ gysinWt m * swapF ft m := by
    funext m; fin_cases m <;> rfl
  have hswap_fz : swapF (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) =
      fun m r => u.1 ^ (gysinWt m - wt5 r) * swapF fz m r := by
    funext m r; fin_cases m <;> rfl
  have hord : ∀ a b c : Fin 5,
      cGysinAOrd (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) a b c s =
        (u⁻¹.1) ^ wt5 s * cGysinAOrd (K := L) f ft fz a b c s := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    unfold cGysinAOrd; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        exact hraw013 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        exact hraw023 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        exact hraw123 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, rawCA124, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw013 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, rawCA014, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw123 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, rawCA024, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw023 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 1).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        exact hraw134 h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        exact hraw034 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 2 * f 2) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 2).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, rawCA234, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw034 (swapF f) (swapF ft) (swapF fz) h.1 h.2.2 h.2.1 h'.1 h'.2.2 h'.2.1)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 2 * f 2) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 2).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · rw [mul_zero]
  unfold cGysinA
  split_ifs
  · exact hord i j k
  · rw [hord i k j, mul_neg]
  · rw [hord j i k, mul_neg]
  · exact hord j k i
  · exact hord k i j
  · rw [hord k j i, mul_neg]
  · rw [mul_zero]

private lemma mv_pderiv_homog {R : Type*} [CommRing R] {P : MvPolynomial (Fin 4) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (j : Fin 4) : (MvPolynomial.pderiv j P).IsHomogeneous (d - 1) := by
  intro m hm
  have hne : (MvPolynomial.pderiv j P).coeff m ≠ 0 := hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hpne : P.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hdeg := hP hpne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply] at hdeg ⊢
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hdeg
  simp only [Finset.mem_univ, ↓reduceIte] at hdeg
  omega

/-- Transition scaling of `fzRect` across `RectTransData`:
`fzRect ℓ m s = T.L ^ (gysinWt m - wt5 s) * fzRect k m s`. -/
lemma fzRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) (m : Fin 6) (s : Fin 5) :
    secRes sU1xTK hℓ (fzRect ℓ m s) =
      T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s) := by
  have hpd : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d → 1 ≤ d →
      ∀ j : Fin 4, secRes sU1xTK hℓ (dehom ℓ (MvPolynomial.pderiv j P)) =
        T.L.1 ^ (d - 1) * secRes sU1xTK hk (dehom k (MvPolynomial.pderiv j P)) := fun P hP _ j =>
    T.dehom_eq (MvPolynomial.pderiv j P) (mv_pderiv_homog hP j)
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hwj : ∀ j : Fin 4, wt5 j.castSucc = 1 := fun j => by fin_cases j <;> decide
  fin_cases m
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd Q2_R1 hQ2 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd h_R1 hh (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_one]
      change (1 : Sec sU1xTK W) = T.L.1 ^ (2 - 2) * 1
      simp
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd Q1_R1 hQ1 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_sub, map_mul, map_ofNat]
      rw [T.u_eq, T.dehom_eq Q1_R1 hQ1]
      change 2 * (T.L.1 ^ 2 * secRes sU1xTK hk (uRect k)) - T.L.1 ^ 2 * secRes sU1xTK hk (dehom k Q1_R1) =
        T.L.1 ^ (4 - 2) * (2 * secRes sU1xTK hk (uRect k) - secRes sU1xTK hk (dehom k Q1_R1))
      ring
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, map_mul, map_sub, map_ofNat, hwj]
      rw [T.u_eq, T.dehom_eq Q1_R1 hQ1, hpd Q1_R1 hQ1 (by decide) j]
      change _ = T.L.1 ^ (4 - 1) * _
      ring
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd g2_R1 hg2 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd (A_R1 - B_R1) hAB (by decide) j

/-- Compatibility between `FptCechOmegaLift.PhiForm` and `FptGysinBindAlg.phiFormVal`. -/
lemma PhiForm_val_eq_phiFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i : Fin 5) :
    (FptCechOmegaLift.PhiForm z ω i).1 =
      FptGysinBindAlg.phiFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i := rfl

/-- Compatibility between `FptCechOmegaLift.ThetaForm` and `FptGysinBindAlg.thetaFormVal`. -/
lemma ThetaForm_val_eq_thetaFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i j : Fin 5) :
    (FptCechOmegaLift.ThetaForm z ω i j).1 =
      FptGysinBindAlg.thetaFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i j := rfl

end FptGysinBindCup

end

universe u v

theorem solution : FptGysinBindCup.GysinBindCupScaleBundle.{u, v} where
  cGysinA_scale := FptGysinBindCup.cGysinA_scale
  fzRect_trans := FptGysinBindCup.fzRect_trans
  PhiForm_val_eq_phiFormVal := FptGysinBindCup.PhiForm_val_eq_phiFormVal
  ThetaForm_val_eq_thetaFormVal := FptGysinBindCup.ThetaForm_val_eq_thetaFormVal
