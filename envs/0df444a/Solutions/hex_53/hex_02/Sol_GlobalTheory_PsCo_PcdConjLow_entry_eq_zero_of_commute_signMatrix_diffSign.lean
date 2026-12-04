-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.entry_eq_zero_of_commute_signMatrix_diffSign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:36:31.10493+00:00
-- url     : https://prove2.me/submissions/87fedcc1-4590-4fa7-a3bd-f1d674ec25ae

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_d5.hex_ab.Thm_GlobalTheory_PsCo_PcdConjLow_mul_signMatrix_apply
import Theorems.hex_aa.hex_ac.Thm_GlobalTheory_PsCo_PcdConjLow_signMatrix_mul_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM Jm Kset inUJ)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (h : g * Jm ε = Jm ε * g) (a b : Fin n) (hab : ε a ≠ ε b) :
    g a b = 0 := by
  have h1 := congrFun (congrFun h a) b
  rw [mul_signMatrix_apply, signMatrix_mul_apply] at h1
  have h2 : g a b * ((if ε b then (1 : ℂ) else -1) - (if ε a then 1 else -1)) = 0 := by
    rw [mul_sub, h1]; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · exfalso
    cases ha : ε a <;> cases hb : ε b <;> first
      | exact absurd (ha.trans hb.symm) hab
      | (rw [ha, hb] at h3; norm_num at h3)
end GlobalTheory.PsCo.PcdConjLow
