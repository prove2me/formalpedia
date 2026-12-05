-- Prove2me | solution 1 for GlobalTheory.TopInv.entB_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:23.242717+00:00
-- url     : https://prove2.me/submissions/be40d1f4-a03d-454e-8904-be0ea0ed3803

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_3e.hex_63.Thm_GlobalTheory_TopInv_entB_col
import Theorems.hex_6b.hex_f2.Thm_GlobalTheory_TopInv_entB_row
import Theorems.hex_be.hex_81.Thm_GlobalTheory_TopInv_fIdx_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
theorem solution {n' n : ℕ} (k₀ : ℕ) (ex' ex : ℕ → ℕ) (z : HomE E (n' + 0) (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) (p p' : ℕ) : IntAt P (entB q k₀ 0 n' 0 n ex' ex z p p' / q) := by
  by_cases hp : p < n + 0
  · by_cases hp' : p' < n' + 0
    · have e : eN E (n' + 0) p' = Pi.single ⟨p', hp'⟩ 1 := by
        funext l
        simp [eN, Pi.single_apply, Fin.ext_iff]
      simp only [entB, fIdx_zero, atN, dif_pos hp, scE, e]
      rw [if_pos (by omega), if_pos (by omega)]
      simpa using hz ⟨p', hp'⟩ ⟨p, hp⟩
    · rw [entB_col k₀ ex' ex z p hp', zero_div]
      exact zero_mem (intS P)
  · rw [entB_row k₀ ex' ex z p' hp, zero_div]
    exact zero_mem (intS P)
