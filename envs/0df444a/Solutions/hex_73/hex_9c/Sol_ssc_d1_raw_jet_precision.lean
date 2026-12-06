-- Prove2me | solution 1 for ssc_d1_raw_jet_precision
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:28.998952+00:00
-- url     : https://prove2.me/submissions/19d2e16e-6053-42c5-8531-6b443b53b5bf

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Theorems.hex_bb.hex_39.Thm_ssc_d1_integral_jet_inverse
import Theorems.hex_19.hex_97.Thm_ssc_d1_grid_precision
import Mathlib.Tactic.Positivity


theorem solution {a : ℕ} (u M p : ℕ) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (exact approx : Ssc.D1.Grid a → Polynomial ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 ((approx t).coeff j - (exact t).coeff j) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h approx -
      Ssc.D1.recoverLocalJets rep u h exact) ≤ 1/(2:ℚ)^p := by
  let h := (3*M+u-1)/u
  let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
  let inv := fun t => Ssc.D1.inverseJet (order t) (Ssc.D1.localGridWeight rep u h t)
  let D := fun t : Ssc.D1.Grid a => 2^(a-Ssc.D1.gridLevel t)
  dsimp only
  intro error
  apply ssc_d1_grid_precision u M p uM rep lift (fun t j => (exact t*inv t).coeff j)
    (fun t j => (approx t*inv t).coeff j)
  intro t ht j hj
  let bound : ℚ := 1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))
  change padicNorm 2 ((approx t*inv t).coeff j - (exact t*inv t).coeff j) ≤ bound
  rw [← Polynomial.coeff_sub, ← sub_mul, Polynomial.coeff_mul]
  apply padicNorm.sum_le' _ (by dsimp [bound]; positivity)
  intro z hz
  have index := Finset.mem_antidiagonal.mp hz
  have coeffBound := error t ht z.1 (Nat.lt_of_le_of_lt (by omega) hj)
  have invBound := ((ssc_d1_integral_jet_inverse rep lift u h (order t) t).1 z.2).2
  rw [padicNorm.mul,Polynomial.coeff_sub]
  exact (mul_le_mul_of_nonneg_right coeffBound (padicNorm.nonneg _)).trans
    (mul_le_of_le_one_right (by positivity) invBound)
