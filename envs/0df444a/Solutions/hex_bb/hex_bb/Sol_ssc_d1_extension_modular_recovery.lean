-- Prove2me | solution 1 for ssc_d1_extension_modular_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:11.612295+00:00
-- url     : https://prove2.me/submissions/a3b1e7e4-69a6-4115-af0f-03d54bc5f9ab

import Definitions.hex_20.hex_49.Def_SscTowerJets
import Definitions.hex_92.hex_ea.Def_SscResidues
import Theorems.hex_fc.hex_4d.Thm_ssc_d1_extension_recovery
import Theorems.hex_4d.hex_f1.Thm_ssc_d1_residue_accuracy

theorem solution {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) {f : Polynomial ℚ} (mon : f.Monic) (ell j i : ℕ)
    (F : Polynomial (Ssc.D1.CoefficientTower f ell)) (degree : F.natDegree ≤ M*(2*2^a-1))
    (data : Ssc.D1.Grid a → Polynomial (Ssc.D1.CoefficientTower f ell)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let coord := Ssc.D1.coordinateLinear mon ell j i
    let shift := fun t => Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
    coord (F.eval 0) ∈ Ssc.D1.dyadicIntegers →
    (∀ t ∈ nodes, ∀ k < order t, Ssc.D1.sameResidue (p+8*h*D t+8*M*(a+1))
      (coord ((data t).coeff k)) (coord ((F.comp ((shift t).map (algebraMap ℚ _))).coeff k))) →
    Ssc.D1.sameResidue p (Ssc.D1.recoverLocalJets rep u h (fun t => Ssc.D1.projectPolynomial coord (data t)))
      (coord (F.eval 0)) := by
  dsimp only
  intro integral samples
  apply (ssc_d1_residue_accuracy _ _ _).mpr
  refine ⟨integral,?_⟩
  apply ssc_d1_extension_recovery u M p hu uM rep lift mon ell j i F degree data
  intro t ht k hk
  exact ((ssc_d1_residue_accuracy _ _ _).mp (samples t ht k hk)).2
