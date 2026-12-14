-- Prove2me | solution 1 for FourCubes.Recovery.d1_coprime_d2
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:50:15.298106+00:00
-- url     : https://prove2.me/submissions/dd15854e-8c2d-42f8-bef1-598a392646f4

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor

set_option autoImplicit false


section

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes







private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩

private theorem dvd_igcd3_iff {d a b c : ℤ} : d ∣ igcd3 a b c ↔ d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  simp only [igcd3, dvd_igcd_iff]





private theorem coprime_of_no_common_prime {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) : IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hn
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
  have hpz : (p : ℤ) ∣ igcd a b := Int.natCast_dvd_natCast.mpr hpd
  exact h p hp (hpz.trans (igcd_left a b)) (hpz.trans (igcd_right a b))

private theorem prime_cannot_dvd_one {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ (1 : ℤ)) :
    False := by
  have hd' : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact mod_cast hd)
  exact hp.ne_one (Nat.dvd_one.mp hd')



private theorem no_common_prime_of_primitive {p : ℕ} (hp : p.Prime) {a b c : ℤ}
    (h : igcd3 a b c = 1) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) (hc : (p : ℤ) ∣ c) :
    False := by
  exact prime_cannot_dvd_one hp (h ▸ dvd_igcd3_iff.mpr ⟨ha, hb, hc⟩)


private theorem prime_dvd_sq {p : ℕ} (hp : p.Prime) {a : ℤ}
    (h : (p : ℤ) ∣ a ^ 2) : (p : ℤ) ∣ a := by
  have H := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp (by simpa [pow_two] using h)
  exact H.elim id id

namespace Quadruple











end Quadruple

namespace Recovery



























theorem _root_.solution {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1) :
    IsCoprime (d1 v) (d2 v) := by
  apply coprime_of_no_common_prime
  intro l hl h1 h2
  have hc := h1.trans (igcd_left v.c (p v))
  have hp := h1.trans (igcd_right v.c (p v))
  have hab := dvd_add (h2.trans (igcd_left (v.a + v.b - v.c) (p v))) hc
  have hab' : (l : ℤ) ∣ v.a + v.b := by simpa only [sub_add_cancel] using hab
  have hb2 : (l : ℤ) ∣ v.b ^ 2 := by
    have hs := dvd_sub hp (dvd_mul_of_dvd_right hab' v.a)
    have he : p v - v.a * (v.a + v.b) = v.b ^ 2 := by
      unfold p Eisenstein.norm
      ring
    rwa [he] at hs
  have hb := prime_dvd_sq hl hb2
  have ha : (l : ℤ) ∣ v.a := by simpa only [add_sub_cancel_right] using dvd_sub hab' hb
  exact no_common_prime_of_primitive hl hprim ha hb hc











end Recovery
end FourCubes

end
