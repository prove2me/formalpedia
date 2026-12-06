-- Prove2me | solution 1 for ssc_d1_integral_jet_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:28.15451+00:00
-- url     : https://prove2.me/submissions/48a5843e-2a33-4757-b21b-9b896eb96608

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Theorems.hex_12.hex_ca.Thm_ssc_d1_grid_valuation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
private theorem integralSlope {a : ℕ} (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ q, (rep q:Ssc.D1.Grid a)=q) (t q : Ssc.D1.Grid a) (distinct : t ≠ q) :
    padicNorm 2 ((2:ℚ)^(a+1)/((rep t:ℚ)-rep q)) ≤ 1 := by
  have dl : ((rep t-rep q:ℤ):Ssc.D1.Grid a)=t-q := by simp [lift]
  have nonzero : rep t-rep q ≠ 0 := fun eq => sub_ne_zero.mpr distinct (by simpa [eq] using dl.symm)
  have nq : (rep t:ℚ)-(rep q:ℚ) ≠ 0 := by exact_mod_cast nonzero
  have val := ssc_d1_grid_valuation _ (sub_ne_zero.mpr distinct) _ dl
  have denom : padicValRat 2 ((rep t:ℚ)-rep q) = (Ssc.D1.gridLevel (t-q):ℤ) := by
    rw [← Int.cast_sub, padicValRat.of_int,val.1]
  have num : padicValRat 2 ((2:ℚ)^(a+1)) = (a+1:ℕ) := by
    rw [padicValRat.pow,show padicValRat 2 2=1 from padicValRat.self (by decide : 1<2),mul_one]
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero (by positivity) nq)]
  apply zpow_le_one_of_nonpos₀ (by norm_num : 1 ≤ (2:ℚ))
  rw [padicValRat.div (by positivity) nq,denom,num]
  have bound := val.2
  omega

theorem solution {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ q, (rep q : Ssc.D1.Grid a)=q)
    (u h k : ℕ) (t : Ssc.D1.Grid a) :
    let E := Ssc.D1.localGridWeight rep u h t
    let Q := Ssc.D1.inverseJet k E
    (∀ j, padicNorm 2 (E.coeff j) ≤ 1 ∧ padicNorm 2 (Q.coeff j) ≤ 1) ∧
      (Polynomial.X:Polynomial ℚ)^k ∣ E*Q-1 := by
  classical
  let S := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  let slope := fun q : ↥S => (⟨(2:ℚ)^(a+1)/((rep t:ℚ)-rep q.val),
    integralSlope rep lift t q.val (Finset.mem_erase.mp q.property).1.symm⟩ : Ssc.D1.dyadicIntegers)
  let E := Ssc.D1.localGridWeight rep u h t
  let P : Polynomial Ssc.D1.dyadicIntegers := S.attach.prod (fun q =>
    (1+Polynomial.C (slope q)*Polynomial.X)^(h*(u-Ssc.D1.gridLevel q.val)))
  have mapped : P.map Ssc.D1.dyadicIntegers.subtype = E := by
    unfold P E Ssc.D1.localGridWeight
    rw [Polynomial.map_prod]
    have via := Finset.prod_attach S (fun q =>
      (1+Polynomial.C ((2:ℚ)^(a+1)/((rep t:ℚ)-rep q))*Polynomial.X)^(h*(u-Ssc.D1.gridLevel q)))
    rw [← via]
    apply Finset.prod_congr rfl
    intro q _
    simp [slope]
  have invMap : (Ssc.D1.inverseJet k P).map Ssc.D1.dyadicIntegers.subtype = Ssc.D1.inverseJet k E := by
    simp [Ssc.D1.inverseJet,Polynomial.map_sum,mapped]
  constructor
  · intro j
    constructor
    · change padicNorm 2 (E.coeff j) ≤ 1
      rw [← mapped,Polynomial.coeff_map]
      exact (P.coeff j).property
    · change padicNorm 2 ((Ssc.D1.inverseJet k E).coeff j) ≤ 1
      rw [← invMap,Polynomial.coeff_map]
      exact ((Ssc.D1.inverseJet k P).coeff j).property
  · have unit : E.eval 0 = 1 := by simp [E,Ssc.D1.localGridWeight,Polynomial.eval_prod]
    have van : (Polynomial.X:Polynomial ℚ) ∣ (1-E) := by
      simpa only [Polynomial.C_0,sub_zero] using
        (Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot (1-E) 0 by simp [Polynomial.IsRoot,unit]))
    have identity : E*Ssc.D1.inverseJet k E-1 = -(1-E)^k := by
      have eq := mul_neg_geom_sum (1-E) k
      simp only [sub_sub_cancel] at eq
      rw [Ssc.D1.inverseJet,eq]
      ring
    change (Polynomial.X:Polynomial ℚ)^k ∣ E*Ssc.D1.inverseJet k E-1
    rw [identity]
    exact dvd_neg.mpr (pow_dvd_pow_of_dvd van k)
