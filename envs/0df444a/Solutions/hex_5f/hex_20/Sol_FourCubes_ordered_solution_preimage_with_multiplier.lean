-- Prove2me | solution 1 for FourCubes.ordered_solution_preimage_with_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:41:39.086449+00:00
-- url     : https://prove2.me/submissions/d373d06c-ba4a-4b03-b1e6-08ceec9b56eb

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Theorems.hex_a3.hex_46.Thm_FourCubes_Quadruple_content_pos
import Theorems.hex_c1.hex_56.Thm_FourCubes_Recovery_exists_cubic_direction_minimum
import Theorems.hex_c4.hex_9a.Thm_FourCubes_Recovery_exists_lift_minimum

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]



























private theorem conj_conj (a : Eisenstein R) : conj (conj a) = a := by
  ext <;> simp only [conj] <;> ring

private theorem conj_mul (a b : Eisenstein R) : conj (a * b) = conj a * conj b := by
  ext <;> simp only [conj, mul_re, mul_im] <;> ring

private theorem generator_mul_conj (r s : R) :
    generator r s * conj (generator r s) = scalar (norm r s) := by
  ext <;> simp only [generator, conj, norm, scalar, mul_re, mul_im] <;> ring

private theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext <;> simp [scalar]

private theorem lambda_scalar_mul (d : R) (a : Eisenstein R) :
    lambda (scalar d * a) = d * lambda a := by
  simp [lambda, scalar]
  ring

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}







private theorem cubeSum_rotate [CommRing R] (q : Quadruple R) :
    q.rotate.cubeSum = q.cubeSum := by
  simp only [rotate, cubeSum]
  ring

private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring





end Quadruple



section Formula

variable {R : Type*} [CommRing R]




































private theorem cubic_eq_products (v : Triple R) : cubic v = products (lines v) := by
  ext <;>
    simp [cubic, products, lines, line1, line2, line3, line4, line5, line6,
      Eisenstein.lambda, Eisenstein.omega, Eisenstein.conj, Eisenstein.scalar] <;>
    ring



private theorem extract1 (p : Parameters R) :
    line1 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r2 p.s2) * (factors p).h1 := by
  ext <;>
    simp [line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract2 (p : Parameters R) :
    line2 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r2 p.s2)) * (factors p).h2 := by
  ext <;>
    simp [line2, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract3 (p : Parameters R) :
    line3 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r3 p.s3) * (factors p).h3 := by
  ext <;>
    simp [line3, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract4 (p : Parameters R) :
    line4 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r3 p.s3)) * (factors p).h4 := by
  ext <;>
    simp [line4, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract5 (p : Parameters R) :
    line5 (recoveryVector p) =
      (generator p.r2 p.s2 * generator p.r3 p.s3) * (factors p).h5 := by
  ext <;>
    simp [line5, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract6 (p : Parameters R) :
    line6 (recoveryVector p) =
      (generator p.r2 p.s2 * conj (generator p.r3 p.s3)) * (factors p).h6 := by
  ext <;>
    simp [line6, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem lambda_extract {a b c x y z : Eisenstein R} {d : R}
    (h : a * b * c = scalar d) :
    lambda ((a * x) * (b * y) * (c * z)) = d * lambda (x * y * z) := by
  calc
    _ = lambda ((a * b * c) * (x * y * z)) := by
      congr 1
      ac_rfl
    _ = _ := by rw [h, Eisenstein.lambda_scalar_mul]

private theorem products_recovery (p : Parameters R) :
    products (lines (recoveryVector p)) = (products (factors p)).scale p.D := by
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  have hD : (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) = scalar p.D := by
    simp only [e1, e2, e3, Eisenstein.generator_mul_conj, Eisenstein.scalar_mul]
    rfl
  ext
  · simp only [products, lines, Quadruple.scale, extract1, extract3, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * conj e2) * (e1 * e3) * (e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract4, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * e2) * (e1 * conj e3) * (conj e2 * e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract1, extract4, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * e2) * (conj e1 * e3) * (conj e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract3, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * conj e2) * (conj e1 * conj e3) * (e2 * e3) = _
        ac_rfl
      _ = _ := hD

/-- The preprint's polynomial identity D G = k F(R), before cancellation. -/
private theorem formula_mul_D (p : Parameters R) :
    (formula p).scale p.D = (cubic (recoveryVector p)).scale p.k := by
  rw [formula, cubic_eq_products, products_recovery]
  ext <;> simp only [Quadruple.scale] <;> ring





end Formula


















/-- The final cancellation in the inverse proof, once the integer lift has been recovered. -/
private theorem formula_of_recovered_cubic (p : Parameters ℤ) (q : Quadruple ℤ)
    (hD : p.D ≠ 0) (h : cubic (recoveryVector p) = q.scale p.D) :
    formula p = q.scale p.k := by
  have scaled : (formula p).scale p.D = (q.scale p.k).scale p.D := by
    rw [formula_mul_D, h]
    ext <;> simp only [Quadruple.scale] <;> ring
  exact Quadruple.ext
    (mul_left_cancel₀ hD (congrArg Quadruple.x scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.y scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.z scaled))
    (mul_left_cancel₀ hD (congrArg Quadruple.w scaled))

private theorem formula_zero_scale (p : Parameters ℤ) :
    formula { p with k := 0 } = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [formula, Quadruple.scale]



















end FourCubes

end

section

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes





private theorem igcd_nonneg (a b : ℤ) : 0 ≤ igcd a b := Int.natCast_nonneg _

private theorem igcd_left (a b : ℤ) : igcd a b ∣ a := Int.gcd_dvd_left a b

private theorem igcd_right (a b : ℤ) : igcd a b ∣ b := Int.gcd_dvd_right a b

private theorem dvd_igcd {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ igcd a b :=
  Int.dvd_coe_gcd ha hb

private theorem dvd_igcd_iff {d a b : ℤ} : d ∣ igcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨h.trans (igcd_left a b), h.trans (igcd_right a b)⟩,
    fun h => dvd_igcd h.1 h.2⟩


















namespace Quadruple



private theorem dvd_content_iff {d : ℤ} {q : Quadruple ℤ} :
    d ∣ q.content ↔ d ∣ q.x ∧ d ∣ q.y ∧ d ∣ q.z ∧ d ∣ q.w := by
  simp only [content, dvd_igcd_iff, and_assoc]

private theorem content_nonneg (q : Quadruple ℤ) : 0 ≤ q.content := igcd_nonneg _ _



private theorem content_scale (q : Quadruple ℤ) (m : ℤ) (hm : 0 ≤ m) :
    (q.scale m).content = m * q.content := by
  simp only [scale, content, igcd, Int.gcd_mul_left, Nat.cast_mul,
    Int.natAbs_of_nonneg hm]

end Quadruple

namespace Recovery























private theorem p_pos {v : Triple ℤ} (hh : 0 < height v) : 0 < p v := by
  unfold height at hh
  have hne : v.a - v.b ≠ 0 := by omega
  have hsq : 0 < (v.a - v.b) ^ 2 := sq_pos_of_ne_zero hne
  have heq : 4 * p v = (v.a-v.b)^2+3*(v.a+v.b)^2 := by
    unfold p Eisenstein.norm
    ring
  have h4 : 0 < 4 * p v := heq.symm ▸
    add_pos_of_pos_of_nonneg hsq (mul_nonneg (by decide) (sq_nonneg _))
  omega















end Recovery
end FourCubes

end

section

namespace FourCubes
namespace Recovery





private theorem res_val (x : ℤ) : ((res x).val : ℤ) = x % 3 := by
  simp only [res]
  omega

private theorem res_mod (x : ℤ) : x ≡ ((res x).val : ℤ) [ZMOD 3] := by
  unfold Int.ModEq
  rw [res_val, Int.emod_emod]



private theorem signed_bounds : ∀ a : Fin 3, -1 ≤ signed a ∧ signed a ≤ 1 := by decide

private theorem signed_cube : ∀ a : Fin 3, (a.val : ℤ)^3 ≡ signed a [ZMOD 9] := by decide

private theorem cube_mod (x : ℤ) : x^3 ≡ signed (res x) [ZMOD 9] := by
  apply Int.ModEq.trans _ (signed_cube (res x))
  rw [res_val, Int.modEq_iff_dvd]
  let a := x / 3
  let b := x % 3
  have hx : 3*a+b=x := by omega
  refine ⟨-(a*b^2+3*a^2*b+3*a^3), ?_⟩
  change b^3-x^3 = _
  calc
    _ = b^3-(3*a+b)^3 := congrArg (fun y : ℤ => b^3-y^3) hx.symm
    _ = _ := by ring

private theorem signed_balance (q : Quadruple ℤ) (h : q.cubeSum = 0) :
    signed (res q.x)+signed (res q.y)+signed (res q.z)+signed (res q.w)=0 := by
  have hm := (((cube_mod q.x).add (cube_mod q.y)).add (cube_mod q.z)).add (cube_mod q.w)
  change q.x^3+q.y^3+q.z^3+q.w^3=0 at h
  rw [h, Int.modEq_iff_dvd, sub_zero] at hm
  obtain ⟨k,hk⟩ := hm
  have h1 := signed_bounds (res q.x)
  have h2 := signed_bounds (res q.y)
  have h3 := signed_bounds (res q.z)
  have h4 := signed_bounds (res q.w)
  omega



private theorem finite_order :
    ∀ a b c d : Fin 3,
      signed a + signed b + signed c + signed d = 0 →
      ¬ (a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0) →
      GoodOrder (fromResidues a b c d) ∨ GoodOrder (fromResidues a c d b) ∨
      GoodOrder (fromResidues a d b c) := by
  unfold GoodOrder
  decide

private theorem lift_order (q : Quadruple ℤ)
    (h : GoodOrder (fromResidues (res q.x) (res q.y) (res q.z) (res q.w))) :
    GoodOrder q := by
  rcases h with ⟨ha,hb,hc⟩
  have hx := res_mod q.x
  have hy := res_mod q.y
  have hz := res_mod q.z
  have hw := res_mod q.w
  exact ⟨(hx.add hy).trans ha, (hx.add hz).trans (hb.trans (hy.neg.sub hw).symm),
    fun hh => hc ((hx.add hz).symm.trans hh)⟩

/-- A nonzero residue modulo 3 is enough to choose one of the three orders. -/
private theorem exists_good_order (q : Quadruple ℤ) (h : q.cubeSum = 0)
    (hn : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w)) :
    GoodOrder q ∨ GoodOrder q.rotate ∨ GoodOrder q.rotate.rotate := by
  have hr : ¬ ((res q.x).val = 0 ∧ (res q.y).val = 0 ∧ (res q.z).val = 0 ∧ (res q.w).val = 0) := by
    intro ⟨h1,h2,h3,h4⟩
    apply hn
    simp only [Int.dvd_iff_emod_eq_zero, ← res_val]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  rcases finite_order _ _ _ _ (signed_balance q h) hr with hq | hq | hq
  · exact Or.inl (lift_order q hq)
  · exact Or.inr (Or.inl (lift_order q.rotate hq))
  · exact Or.inr (Or.inr (lift_order q.rotate.rotate hq))

end Recovery
end FourCubes

end

section

namespace FourCubes
namespace Quadruple

private theorem scale_scale {R : Type*} [CommRing R] (x : Quadruple R) (a b : R) :
    (x.scale b).scale a = x.scale (a*b) := by
  ext <;> simp only [scale, mul_assoc]

private theorem scale_rotate {R : Type*} [CommRing R] (x : Quadruple R) (a : R) :
    x.rotate.scale a = (x.scale a).rotate := rfl

private theorem rotate_three {R : Type*} (x : Quadruple R) : x.rotate.rotate.rotate = x := by
  cases x
  rfl

private theorem scale_injective {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    {x y : Quadruple R} (h : x.scale a = y.scale a) : x=y :=
  Quadruple.ext
    (mul_left_cancel₀ ha (congrArg Quadruple.x h))
    (mul_left_cancel₀ ha (congrArg Quadruple.y h))
    (mul_left_cancel₀ ha (congrArg Quadruple.z h))
    (mul_left_cancel₀ ha (congrArg Quadruple.w h))

private theorem content_scale_natAbs (q : Quadruple ℤ) (m : ℤ) :
    (q.scale m).content = (m.natAbs : ℤ) * q.content := by
  simp only [scale, content, igcd, Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_natCast]

private theorem content_rotate (q : Quadruple ℤ) : q.rotate.content = q.content := by
  apply Int.dvd_antisymm q.rotate.content_nonneg q.content_nonneg
  · obtain ⟨hx,hz,hw,hy⟩ := dvd_content_iff.mp (dvd_refl q.rotate.content)
    exact dvd_content_iff.mpr ⟨hx,hy,hz,hw⟩
  · obtain ⟨hx,hy,hz,hw⟩ := dvd_content_iff.mp (dvd_refl q.content)
    exact dvd_content_iff.mpr ⟨hx,hz,hw,hy⟩

end Quadruple

namespace Recovery

private theorem primitive_reduction (x : Quadruple ℤ)
    (hn : x ≠ ⟨0,0,0,0⟩) (hx : x.cubeSum=0) :
    ∃ q : Quadruple ℤ, q.scale x.content=x ∧ q.content=1 ∧ q.cubeSum=0 := by
  let m := x.content
  have hm := Quadruple.content_pos hn
  obtain ⟨hxD,hyD,hzD,hwD⟩ := Quadruple.dvd_content_iff.mp (dvd_refl m)
  let q : Quadruple ℤ := ⟨x.x/m,x.y/m,x.z/m,x.w/m⟩
  have heq : q.scale m = x :=
    Quadruple.ext (Int.mul_ediv_cancel_of_dvd hxD) (Int.mul_ediv_cancel_of_dvd hyD)
      (Int.mul_ediv_cancel_of_dvd hzD) (Int.mul_ediv_cancel_of_dvd hwD)
  have hprim : q.content=1 := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    rw [← Quadruple.content_scale q m (le_of_lt hm), heq, mul_one]
  have hsum : m^3*q.cubeSum=0 := by rw [← Quadruple.cubeSum_scale,heq,hx]
  exact ⟨q,heq,hprim,(mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (ne_of_gt hm))⟩

private theorem sign_mul_self_natAbs (b : ℤ) (h : b ≠ 0) : b*b.sign=(b.natAbs : ℤ) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · have H : (b.natAbs : ℤ) = -b := by
      simpa using Int.natAbs_of_nonneg (a := -b) (by omega)
    rw [H,Int.sign_eq_neg_one_of_neg hn]
    ring
  · rw [Int.natAbs_of_nonneg (le_of_lt hp),Int.sign_eq_one_of_pos hp,mul_one]

private theorem sign_square (b : ℤ) (h : b ≠ 0) : b.sign*b.sign=1 := by
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [Int.sign_eq_neg_one_of_neg hn]
    norm_num
  · rw [Int.sign_eq_one_of_pos hp,one_mul]

private theorem good_order_preimage (x : Quadruple ℤ) (hprim : x.content=1)
    (hx : x.cubeSum=0) (ho : GoodOrder x) (M : ℤ) :
    ∃ P : Parameters ℤ, P.k.natAbs = M.natAbs ∧ formula P=x.scale M := by
  obtain ⟨v,hh,h3,hv,heq⟩ := exists_cubic_direction_minimum x hx ho
  let B := -x.y-x.w
  have hB : B ≠ 0 := by
    intro hb
    exact ho.2.2 (by
      have h := ho.2.1
      change x.x+x.z ≡ B [ZMOD 3] at h
      simpa [hb] using h)
  let D := (cubic v).content
  let H := height v * p v
  have hH : 0 < H := mul_pos hh (p_pos hh)
  change (cubic v).scale B = x.scale H at heq
  have hcontent : (B.natAbs : ℤ) * D = H := by
    have h := congrArg Quadruple.content heq
    rw [Quadruple.content_scale_natAbs, Quadruple.content_scale x H (le_of_lt hH),
      hprim,mul_one] at h
    exact h
  have hD : D ≠ 0 := by
    intro h
    rw [h,mul_zero] at hcontent
    omega
  have hbD : B*(D*B.sign) = H := by
    calc
      _ = (B*B.sign)*D := by ring
      _ = _ := by rw [sign_mul_self_natAbs B hB,hcontent]
  have hF : cubic v = (x.scale B.sign).scale D := by
    apply Quadruple.scale_injective hB
    rw [heq, Quadruple.scale_scale, Quadruple.scale_scale, mul_assoc, hbD]
  obtain ⟨P,hR,hDP,hk⟩ := exists_lift_minimum v hv hh h3 (M*B.sign)
  have hrecovery : cubic (recoveryVector P) = (x.scale B.sign).scale P.D := by
    rw [hR, show P.D = D from hDP]
    exact hF
  refine ⟨P,?_,?_⟩
  · rw [hk,Int.natAbs_mul]
    rcases lt_or_gt_of_ne hB with h | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign_eq_one_of_pos h]
  · have hDP0 : P.D ≠ 0 := by rw [hDP]; exact hD
    rw [formula_of_recovered_cubic P (x.scale B.sign) hDP0 hrecovery]
    rw [hk,Quadruple.scale_scale,mul_assoc,sign_square B hB,mul_one]

end Recovery

/-- Every ordered integer solution is reached by the single eleven-parameter
polynomial map, in one of its three fixed cyclic output orders. -/
theorem _root_.solution (x : Quadruple ℤ) (hx : x.cubeSum=0) :
    ∃ P : Parameters ℤ, P.k.natAbs = x.content.natAbs ∧
      (formula P=x ∨ (formula P).rotate=x ∨ (formula P).rotate.rotate=x) := by
  by_cases h0 : x=⟨0,0,0,0⟩
  · let P : Parameters ℤ := ⟨0,0,0,0,0,0,0,0,0,0,0⟩
    exact ⟨{P with k:=0}, by rw [h0]; decide, Or.inl ((formula_zero_scale P).trans h0.symm)⟩
  obtain ⟨q,hq,hp,hs⟩ := Recovery.primitive_reduction x h0 hx
  have hn3 : ¬ ((3 : ℤ) ∣ q.x ∧ (3 : ℤ) ∣ q.y ∧ (3 : ℤ) ∣ q.z ∧ (3 : ℤ) ∣ q.w) := by
    intro hd
    have H := Quadruple.dvd_content_iff.mpr hd
    rw [hp] at H
    norm_num at H
  rcases Recovery.exists_good_order q hs hn3 with ho | ho | ho
  · obtain ⟨P,hk,hP⟩ := Recovery.good_order_preimage q hp hs ho x.content
    exact ⟨P,hk,Or.inl (hP.trans hq)⟩
  · have hpr : q.rotate.content = 1 := q.content_rotate.trans hp
    have hsr : q.rotate.cubeSum = 0 := q.cubeSum_rotate.trans hs
    obtain ⟨P,hk,hP⟩ := Recovery.good_order_preimage q.rotate hpr hsr ho x.content
    refine ⟨P,hk,Or.inr (Or.inr ?_)⟩
    rw [hP, Quadruple.scale_rotate, hq]
    exact x.rotate_three
  · have hpr : q.rotate.rotate.content = 1 :=
      q.rotate.content_rotate.trans (q.content_rotate.trans hp)
    have hsr : q.rotate.rotate.cubeSum = 0 :=
      q.rotate.cubeSum_rotate.trans (q.cubeSum_rotate.trans hs)
    obtain ⟨P,hk,hP⟩ := Recovery.good_order_preimage q.rotate.rotate hpr hsr ho x.content
    refine ⟨P,hk,Or.inr (Or.inl ?_)⟩
    rw [hP,Quadruple.scale_rotate,Quadruple.scale_rotate,hq]
    exact x.rotate_three









end FourCubes

end
