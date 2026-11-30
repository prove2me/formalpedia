-- Prove2me | solution 1 for FrozenGapTwistXYZ.closure_iff
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T07:22:41.141386+00:00
-- url     : https://prove2.me/submissions/66adffe1-0c9a-4277-a8f5-541409ff13be

import Mathlib

namespace FrozenGapTwistXYZ

theorem twist_param (A D u w : ℤ) (h : IsCoprime A D) :
    (∃ t, A * u + D * w = t * (D ^ 2 + D * A + A ^ 2)) ↔
      ∃ t r, u = t * A + D * r ∧ w = t * D + A * (t - r) := by
  constructor
  · rintro ⟨t, ht⟩
    have hDA : IsCoprime D A := h.symm
    rcases h with ⟨m, n, hmn⟩
    by_cases hD0 : D = 0
    · subst D
      have hmA : m * A = 1 := by
        simpa using hmn
      have hEq : A * u = t * A ^ 2 := by
        simpa using ht
      have hu : u = t * A := by
        calc
          u = (m * A) * u := by rw [hmA]; ring
          _ = m * (A * u) := by ring
          _ = m * (t * A ^ 2) := by rw [hEq]
          _ = t * A := by
            calc
              m * (t * A ^ 2) = t * (m * A) * A := by ring
              _ = t * A := by rw [hmA]; ring
      refine ⟨t, t - m * w, by rw [hu]; ring, ?_⟩
      calc
        w = (m * A) * w := by rw [hmA]; ring
        _ = A * (m * w) := by ring
        _ = t * 0 + A * (t - (t - m * w)) := by ring
    · have hArel : A * (u - t * A) = D * (t * (D + A) - w) := by
        calc
          A * (u - t * A) = (A * u + D * w) - t * A ^ 2 - D * w := by ring
          _ = t * (D ^ 2 + D * A + A ^ 2) - t * A ^ 2 - D * w := by
            rw [ht]
          _ = D * (t * (D + A) - w) := by ring
      have hDdiv : D ∣ A * (u - t * A) :=
        ⟨t * (D + A) - w, hArel⟩
      have hUd : D ∣ u - t * A :=
        hDA.dvd_of_dvd_mul_left hDdiv
      obtain ⟨r, hr⟩ := hUd
      have hu : u = t * A + D * r := by
        calc
          u = (u - t * A) + t * A := by ring
          _ = D * r + t * A := by rw [hr]
          _ = t * A + D * r := by ring
      have hDw : D * w = D * (t * D + A * (t - r)) := by
        rw [hu] at ht
        calc
          D * w = (A * (t * A + D * r) + D * w) -
              A * (t * A + D * r) := by ring
          _ = t * (D ^ 2 + D * A + A ^ 2) -
              A * (t * A + D * r) := by rw [ht]
          _ = D * (t * D + A * (t - r)) := by ring
      have hzero : D * (w - (t * D + A * (t - r))) = 0 := by
        calc
          D * (w - (t * D + A * (t - r))) =
              D * w - D * (t * D + A * (t - r)) := by ring
          _ = 0 := by rw [hDw]; ring
      rcases mul_eq_zero.mp hzero with hD | hw
      · exact (hD0 hD).elim
      · exact ⟨t, r, hu, sub_eq_zero.mp hw⟩
  · rintro ⟨t, r, hu, hw⟩
    refine ⟨t, ?_⟩
    rw [hu, hw]
    ring

theorem closure_iff (A D bX bY bZ : ℤ) (h : IsCoprime A D)
    (h3 : IsCoprime (D - A) (D ^ 2 + D * A + A ^ 2)) :
    (D ^ 3 - A ^ 3) ∣ A ^ 2 * bX + A * D * bY + D ^ 2 * bZ ↔
      ((D - A) ∣ bX + bY + bZ ∧
        (D ^ 2 + D * A + A ^ 2) ∣ A * (bY - bX) + D * (bZ - bX)) := by
  let x : ℤ := D - A
  let phi : ℤ := D ^ 2 + D * A + A ^ 2
  let s : ℤ := bX + bY + bZ
  let v : ℤ := A * (bY - bX) + D * (bZ - bX)
  let num : ℤ := A ^ 2 * bX + A * D * bY + D ^ 2 * bZ

  have hfac : D ^ 3 - A ^ 3 = x * phi := by
    dsimp [x, phi]
    ring
  have hnum1 : num = A ^ 2 * s + x * (A * bY + (D + A) * bZ) := by
    dsimp [num, s, x]
    ring
  have hnum2 : num = phi * bX + D * v := by
    dsimp [num, phi, v]
    ring
  have hA2D : IsCoprime (A ^ 2) D := h.pow_left
  have h3' : IsCoprime x phi := by
    simpa [x, phi] using h3
  have hAX : IsCoprime A x := by
    rcases h with ⟨m, k, hmk⟩
    refine ⟨m + k, k, ?_⟩
    dsimp [x]
    calc
      (m + k) * A + k * (D - A) = m * A + k * D := by ring
      _ = 1 := hmk
  have hphiD : IsCoprime phi D := by
    rcases hA2D with ⟨m, k, hmk⟩
    refine ⟨m, k - m * (D + A), ?_⟩
    dsimp [phi]
    calc
      m * (D ^ 2 + D * A + A ^ 2) + (k - m * (D + A)) * D =
          m * A ^ 2 + k * D := by ring
      _ = 1 := hmk

  constructor
  · intro hdiv
    change (D ^ 3 - A ^ 3) ∣ num at hdiv
    rw [hfac] at hdiv
    rcases hdiv with ⟨c, hc⟩
    have hxn : x ∣ num := by
      refine ⟨phi * c, ?_⟩
      calc
        num = (x * phi) * c := hc
        _ = x * (phi * c) := by ring
    have hphin : phi ∣ num := by
      refine ⟨x * c, ?_⟩
      calc
        num = (x * phi) * c := hc
        _ = phi * (x * c) := by ring
    rcases hxn with ⟨cx, hcx⟩
    have hA2s : x ∣ A ^ 2 * s := by
      refine ⟨cx - (A * bY + (D + A) * bZ), ?_⟩
      calc
        A ^ 2 * s = num - x * (A * bY + (D + A) * bZ) := by
          rw [hnum1]
          ring
        _ = x * cx - x * (A * bY + (D + A) * bZ) := by rw [hcx]
        _ = x * (cx - (A * bY + (D + A) * bZ)) := by ring
    have hxA2 : IsCoprime x (A ^ 2) := hAX.symm.pow_right
    have hs : x ∣ s := hxA2.dvd_of_dvd_mul_left hA2s
    rcases hphin with ⟨cphi, hcphi⟩
    have hDv : phi ∣ D * v := by
      refine ⟨cphi - bX, ?_⟩
      calc
        D * v = num - phi * bX := by rw [hnum2]; ring
        _ = phi * cphi - phi * bX := by rw [hcphi]
        _ = phi * (cphi - bX) := by ring
    have hv : phi ∣ v := hphiD.dvd_of_dvd_mul_left hDv
    exact ⟨hs, hv⟩
  · rintro ⟨hs, hv⟩
    change x ∣ s at hs
    change phi ∣ v at hv
    rcases hs with ⟨cs, hcs⟩
    rcases hv with ⟨cv, hcv⟩
    have hxn : x ∣ num := by
      refine ⟨A ^ 2 * cs + (A * bY + (D + A) * bZ), ?_⟩
      calc
        num = A ^ 2 * s + x * (A * bY + (D + A) * bZ) := hnum1
        _ = A ^ 2 * (x * cs) + x * (A * bY + (D + A) * bZ) := by
          rw [hcs]
        _ = x * (A ^ 2 * cs + (A * bY + (D + A) * bZ)) := by ring
    have hphin : phi ∣ num := by
      refine ⟨bX + D * cv, ?_⟩
      calc
        num = phi * bX + D * v := hnum2
        _ = phi * bX + D * (phi * cv) := by rw [hcv]
        _ = phi * (bX + D * cv) := by ring
    have hprod : x * phi ∣ num := h3'.mul_dvd hxn hphin
    change (D ^ 3 - A ^ 3) ∣ num
    rw [hfac]
    exact hprod

theorem twist_t_ne_zero (A D u t r : ℤ)
    (hu : u = t * A + D * r) (hD : ¬ D ∣ u) : t ≠ 0 := by
  intro ht
  subst t
  apply hD
  exact ⟨r, by simpa using hu⟩

example :
    ((2 : ℤ) ^ 3 - (1 : ℤ) ^ 3) ∣
        ((1 : ℤ) ^ 2 * (1 : ℤ) + (1 : ℤ) * 2 * (1 : ℤ) + 2 ^ 2 * (1 : ℤ)) ↔
      ((2 : ℤ) - (1 : ℤ)) ∣ ((1 : ℤ) + (1 : ℤ) + (1 : ℤ)) ∧
        ((2 : ℤ) ^ 2 + (2 : ℤ) * (1 : ℤ) + (1 : ℤ) ^ 2) ∣
          (1 : ℤ) * ((1 : ℤ) - (1 : ℤ)) + 2 * ((1 : ℤ) - (1 : ℤ)) := by
  have h : IsCoprime (1 : ℤ) 2 := isCoprime_one_left
  have h3 : IsCoprime ((2 : ℤ) - 1)
      ((2 : ℤ) ^ 2 + (2 : ℤ) * 1 + 1 ^ 2) := by
    simpa using (isCoprime_one_left (x := (7 : ℤ)))
  rw [closure_iff (1 : ℤ) 2 1 1 1 h h3]

end FrozenGapTwistXYZ

theorem solution (A D bX bY bZ : ℤ) (h : IsCoprime A D)
    (h3 : IsCoprime (D - A) (D ^ 2 + D * A + A ^ 2)) :
    (D ^ 3 - A ^ 3) ∣ A ^ 2 * bX + A * D * bY + D ^ 2 * bZ ↔
      ((D - A) ∣ bX + bY + bZ ∧
        (D ^ 2 + D * A + A ^ 2) ∣ A * (bY - bX) + D * (bZ - bX)) :=
  FrozenGapTwistXYZ.closure_iff A D bX bY bZ h h3
