-- Prove2me | solution 1 for BookProof.SmGaugeConnection.dirac_gauge_field_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:11:11.452371+00:00
-- url     : https://prove2.me/submissions/00fb99d9-77c6-4e91-9473-c9bfa2012d47

-- Generated from ChapterSmGaugeConnection.lean — solution of BookProof.SmGaugeConnection.dirac_gauge_field_esa
import Mathlib
import Definitions.hex_53.hex_7e.Def_ChapterSmGaugeConnection
import Theorems.hex_c3.hex_a5.Thm_BookProof_SmGaugeConnection_diracGaugeMat_conjTranspose
import Theorems.hex_09.hex_ea.Thm_BookProof_SmDiracYukawa_sm_fermi_esa
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
import Definitions.hex_1d.hex_45.Def_ChapterSmDiracSpinor
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_4b.hex_28.Def_ChapterSmDiracYukawa
open BookProof.SmGaugeConnection




open Matrix Kronecker
open BookProof.YangMillsSU3 BookProof.ChapterCPTHamiltonian BookProof.SmCar
open BookProof.SmDiracYukawa BookProof.SmDiracSpinor BookProof.FarisLavine

noncomputable section

variable {N d : ℕ}

variable {N d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {k : Fin 3 → ℝ} {m1 m2 g : ℝ}
    {T : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ} {A : Fin 8 → Fin 3 → ℝ} (hT : ∀ a, (T a)ᴴ = T a)
    {om : Fin 12 → ℝ} {c0 : ℝ} (hom : ∀ i, 0 ≤ om i) (hc0 : 1 ≤ c0) :
    EssentiallySelfAdjointOn (fullDom 12)
      ((onFull (smFermiHam (Matrix.reindex modeEquiv modeEquiv (diracGaugeMat k m1 m2 g T A))
          (0 : Matrix (Fin 12) (Fin 12) ℂ) 0)).comp
        (Submodule.inclusion (le_refl (fullDom 12)))) :=
  sm_fermi_esa (om := om) (c0 := c0)
      (by rw [Matrix.conjTranspose_reindex, diracGaugeMat_conjTranspose hT]) hom hc0
