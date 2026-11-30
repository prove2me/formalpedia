-- Prove2me | solution 1 for BookProof.ChapterPauliFundamental.sel_lo_ne
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T09:36:12.791294+00:00
-- url     : https://prove2.me/submissions/d890323e-92ce-4235-8081-a1f1eac54e51

-- Generated from ChapterPauliFundamental.lean — solution of BookProof.ChapterPauliFundamental.sel_lo_ne
import Mathlib
import Definitions.hex_d9.hex_a6.Def_ChapterPauliFundamental
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_96.hex_28.Def_ChapterGammaCommutant
open BookProof.ChapterPauliFundamental



open Matrix Finset


open BookProof.ChapterA3 BookProof.ChapterGammaCommutant

variable {A : Fin 4 → M4}

set_option maxHeartbeats 1000000 in
theorem solution : ∀ (μ : Fin 4) (T : Finset (Fin 4)), ∀ ν ∈ sel (lo μ T), ν ≠ μ := by
 decide
