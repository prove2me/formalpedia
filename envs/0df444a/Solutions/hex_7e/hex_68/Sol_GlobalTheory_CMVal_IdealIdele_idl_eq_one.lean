-- Prove2me | solution 1 for GlobalTheory.CMVal.IdealIdele.idl_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:59:22.173834+00:00
-- url     : https://prove2.me/submissions/47f1b004-726f-4daf-b5b1-d016d915ef92

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
import Theorems.hex_9d.hex_12.Thm_GlobalTheory_CMVal_IdealIdele_idl_top
import Theorems.hex_af.hex_16.Thm_GlobalTheory_CMVal_IdealIdele_idl_mul
import Theorems.hex_7c.hex_92.Thm_GlobalTheory_CMVal_IdealIdele_idl_prime
import Theorems.hex_be.hex_0e.Thm_GlobalTheory_CMVal_IdealIdele_ind
import Theorems.hex_8d.hex_e9.Thm_P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae
import Theorems.hex_36.hex_f0.Thm_P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_51.hex_bc.Thm_GlobalTheory_CMVal_unifAt_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.IdealIdele
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : ∀ I : Ideal (𝓞 E), I ≠ ⊥ →
    ¬ w.asIdeal ∣ I → (idl I : Af E) w = 1 := by
  refine ind ?_ ?_
  · intro _; rw [idl_top, one_apply']
  · intro v I hI h hd
    have hw : w ≠ v := by
      rintro rfl
      exact hd (dvd_mul_right _ _)
    rw [idl_mul v.ne_bot hI, mul_apply', h fun h => hd (h.mul_left _), idl_prime, (unifAt_spec v).1 w hw, one_mul]
end GlobalTheory.CMVal.IdealIdele
