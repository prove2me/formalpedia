-- Prove2me | solution 1 for ssc_d1_crossing_row
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:08.752392+00:00
-- url     : https://prove2.me/submissions/75de922c-30f5-4e0e-a45c-6d55da2374d6

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Theorems.hex_40.hex_c6.Thm_ssc_d1_crossing_kernel
import Theorems.hex_2b.hex_61.Thm_ssc_d1_shifted_lift
import Theorems.hex_8c.hex_b3.Thm_ssc_d1_crossing_valuation
import Theorems.hex_12.hex_ca.Thm_ssc_d1_grid_valuation
import Mathlib.Tactic.Linarith


theorem solution {R : Type} [CommRing R] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a : ℕ} (base t : Ssc.D1.Grid a) (different : t≠base) (p : ℕ) (z : R) (precision : (2:R)^(p+1)=0)
    (x y₀ : ℕ) (sameBit : x.testBit (Ssc.D1.gridLevel (t-base)) = y₀.testBit (Ssc.D1.gridLevel (t-base))) :
    ∃ coeff : ℕ → R, (∀ b, (2:R)^(b+1)∣coeff b) ∧
      ∀ (j : ℕ) (r : Ssc.D1.Grid a),
        (r.val:ℤ)=(base.val:ℤ)+y₀-x+2^(Ssc.D1.gridLevel (t-base)+1)*j →
        ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t r ∧
          P.eval₂ hom z=(Finset.range p).sum (fun b => coeff b*(j:R)^b) := by
  let shift := (t.val:ℤ)-(base.val:ℤ)
  let i := Ssc.D1.gridLevel (t-base)
  have lift : (shift:Ssc.D1.Grid a)=t-base := by simp [shift]
  have bounds := ssc_d1_grid_valuation (t-base) (sub_ne_zero.mpr different) shift lift
  have nonzero : shift≠0 := by
    intro eq
    exact sub_ne_zero.mpr different (by simpa [eq] using lift.symm)
  obtain ⟨_,d,odd,split,bound⟩ := ssc_d1_crossing_valuation shift nonzero x y₀ (by simpa [bounds.1] using sameBit)
  let v := padicValInt 2 (shift-(y₀:ℤ)+x)
  have vi : v ≤ i := bound.trans_eq bounds.1
  obtain ⟨Q,hQ⟩ := ssc_d1_shifted_lift base t t
  let coeff := Ssc.D1.tileCoefficient a i v d z (Q.eval₂ hom z)
  refine ⟨coeff,?_,?_⟩
  · intro b
    let U := Ring.inverse ((d:R)+2^(a+1-v)*z)
    have va : v ≤ a := vi.trans bounds.2
    have fa : (2:R)^(a+1-v)=2*2^(a-v) := by rw [show a+1-v=(a-v)+1 by omega,pow_succ]; ring
    have fi : (2:R)^(i+1-v)=2*2^(i-v) := by rw [show i+1-v=(i-v)+1 by omega,pow_succ]; ring
    change (2:R)^(b+1)∣ (2^(a+1-v)*z*Q.eval₂ hom z*U)*(2^(i+1-v)*U)^b
    refine ⟨(2^(a-v)*z*Q.eval₂ hom z*U)*(2^(i-v)*U)^b,?_⟩
    rw [fa,fi,pow_succ]
    simp only [mul_pow]
    ring
  · intro j r location
    obtain ⟨P,hP⟩ := ssc_d1_shifted_lift base t r
    refine ⟨P,hP,?_⟩
    apply (ssc_d1_crossing_kernel hom base t r p i v j (vi.trans bounds.2) vi d odd ?_ P Q hP hQ z precision).1
    change shift-y₀+x=2^v*d at split
    dsimp only [shift] at split
    change (r.val:ℤ)=(base.val:ℤ)+y₀-x+2^(i+1)*j at location
    linarith
