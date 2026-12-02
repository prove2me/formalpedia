-- Prove2me | solution 1 for ErdosStraus242.one_congruence_layer_certificate
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T12:55:31.575268+00:00
-- url     : https://prove2.me/submissions/5bf63fc5-de3d-467e-ab14-0b6390620a75

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242

theorem solution (n x r d e : ℕ) (hr : 2 < r) (hn : r < n) (hx : 0 < x)
    (hl : n+r=4*x) (hc : r.Coprime (n*x)) (hm : d*e=(n*x)^2)
    (ht : r ∣ n*x+d) :
    ErdosStraus242.IsErdosStraus n := by
  let b := n*x
  change d*e=b^2 at hm
  change r.Coprime b at hc
  change r ∣ b+d at ht
  have hcd : r.Coprime d := (hc.pow_right 2).of_dvd_right (show d ∣ b^2 from ⟨e,hm.symm⟩)
  have he : r ∣ b+e := by
    apply hcd.dvd_of_dvd_mul_left
    rw [show d*(b+e)=(b+d)*b by nlinarith only [hm]]
    exact dvd_mul_of_dvd_left ht _
  have hne : d ≠ e := by
    rintro rfl
    have hb : d=b := by nlinarith only [hm, sq_nonneg ((d:ℤ)-b)]
    rw [hb,← two_mul] at ht
    have h := hc.dvd_of_dvd_mul_right ht
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  obtain ⟨y,hy⟩ := ht
  obtain ⟨z,hz⟩ := he
  have hbx : r*x < b := Nat.mul_lt_mul_of_pos_right hn hx
  have hxy : x<y := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have hxz : x<z := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have hyz : y≠z := by rintro rfl; omega
  have hrel : r*y*z=b*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<r)
    nlinarith only [hm, congrArg (fun v : ℕ => v*(b+e)) hy,
      congrArg (fun v : ℕ => r*y*v) hz,congrArg (fun v : ℕ => b*v) hy,
      congrArg (fun v : ℕ => b*v) hz]
  have hQ : (4/n : ℚ)=1/x+1/y+1/z := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast (show y≠0 by omega)
    have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (show z≠0 by omega)
    dsimp [b] at hrel
    field_simp
    norm_cast
    nlinarith only [hrel,congrArg (fun v : ℕ => v*y*z) hl]
  rcases lt_or_gt_of_ne hyz with h|h
  · exact ⟨x,y,z,hx,hxy,h,hQ⟩
  · exact ⟨x,z,y,hx,hxz,h,by rw [hQ]; ring⟩
