-- Prove2me | solution 1 for GlobalTheory.LevelCoprime.trace_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:57.953628+00:00
-- url     : https://prove2.me/submissions/eacb028c-9e09-4f22-97ae-7a30cbb3329f

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotDvdTrace
import Theorems.hex_64.hex_06.Thm_GlobalTheory_LevelCoprime_conj_conj
import Theorems.hex_63.hex_16.Thm_GlobalTheory_LevelCoprime_sigma_conj
import Theorems.hex_6e.hex_80.Thm_GlobalTheory_LevelCoprime_b_sq
import Theorems.hex_a4.hex_f7.Thm_GlobalTheory_LevelCoprime_conj_b
import Theorems.hex_1c.hex_fa.Thm_GlobalTheory_LevelCoprime_agree_on_K
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.LevelCoprime
open Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.LevelCoprime
theorem _root_.solution (x : H.E) (hx : x ∈ H.K) : ∃ r : ℚ, algebraMap ℚ H.E r = x + H.conj x := by
  haveI : IsGalois ℚ H.E := H.hostE_isGalois
  have hmem : x + H.conj x ∈ (⊥ : IntermediateField ℚ H.E) := by
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
    intro σ _
    have hb : σ H.sqrtMinusD = H.sqrtMinusD ∨ σ H.sqrtMinusD = -H.sqrtMinusD := by
      apply sq_eq_sq_iff_eq_or_eq_neg.1
      rw [← map_pow, b_sq, map_neg, map_natCast]
    rw [map_add, sigma_conj]
    rcases hb with hb | hb
    · have := agree_on_K H σ 1 hb x hx
      rw [this]; rfl
    · have := agree_on_K H σ H.conj (hb.trans (conj_b H).symm) x hx
      rw [this, conj_conj, add_comm]
  exact IntermediateField.mem_bot.1 hmem
end GlobalTheory.LevelCoprime
