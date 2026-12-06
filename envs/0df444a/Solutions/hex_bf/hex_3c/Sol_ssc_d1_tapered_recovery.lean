-- Prove2me | solution 1 for ssc_d1_tapered_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:08.75866+00:00
-- url     : https://prove2.me/submissions/29da189e-2dde-4d7a-a807-5fc4489113b3

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Theorems.hex_73.hex_9c.Thm_ssc_d1_raw_jet_precision
import Theorems.hex_92.hex_be.Thm_ssc_d1_exact_grid_recovery


theorem solution {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (F : Polynomial ℚ)
    (degree : F.natDegree ≤ M*(2*2^a-1)) (data : Ssc.D1.Grid a → Polynomial ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let exact := fun t : Ssc.D1.Grid a => F.comp
      (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 ((data t).coeff j - (exact t).coeff j) ≤
      1/(2:ℚ)^(p+8*h*D t+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.recoverLocalJets rep u h data - F.eval 0) ≤ 1/(2:ℚ)^p := by
  dsimp only
  intro error
  rw [← ssc_d1_exact_grid_recovery u M hu uM rep lift F degree]
  exact ssc_d1_raw_jet_precision u M p uM rep lift _ data error
