-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.lebesgue_left_mul_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:58:47.715375+00:00
-- url     : https://prove2.me/submissions/7ad5785a-ded2-4b97-8a5b-b2b6417da216

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_Amp_StabHaar_upperIn_left
import Theorems.hex_84.hex_c6.Thm_GlobalTheory_Amp_StabHaar_pTop_left
import Theorems.hex_10.hex_85.Thm_GlobalTheory_Amp_StabHaar_measurable_rEl
import Theorems.hex_64.hex_90.Thm_GlobalTheory_Amp_StabHaar_map_eq_of_lift
import Theorems.hex_e4.hex_53.Thm_P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_Amp_StabHaar_range_eq_and_injective_parabolic_unipotent_product
import Theorems.hex_01.hex_8a.Thm_GlobalTheory_Amp_StabHaar_measurable_lmulM
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {β : Fin r → ℕ} (hβ : ∀ a b : Fin r, j ≤ b.val → (β a = β b ↔ j ≤ a.val))
    (q₀ : (UTin β → ℂ) × PTop k r j) : (lebR0 k r j β).map (lmulM (rEl k r j β q₀)) = lebR0 k r j β := by
  have h1 : (lebR0 k r j β).map (lmulM (uEmb k r (upperIn β q₀.1))) = lebR0 k r j β := by
    obtain ⟨T, hT, h⟩ := upperIn_left β q₀.1
    refine map_eq_of_lift (measurable_rEl β) (measurable_lmulM _) (hT.prod (MeasurePreserving.id volume)) fun q => ?_
    show uEmb k r (upperIn β q₀.1) * (uEmb k r (upperIn β q.1) * pTop k r j q.2) =
      uEmb k r (upperIn β (T q.1)) * pTop k r j q.2
    rw [← Matrix.mul_assoc, ← UEmb.uEmb_mul, h]
  have h2 : (lebR0 k r j β).map (lmulM (pTop k r j q₀.2)) = lebR0 k r j β := by
    obtain ⟨T, hT, h⟩ := pTop_left q₀.2
    rw [range_eq_and_injective_parabolic_unipotent_product hβ]
    refine map_eq_of_lift (measurable_rEl' β) (measurable_lmulM _) ((MeasurePreserving.id volume).prod hT) fun q => ?_
    show pTop k r j q₀.2 * (pTop k r j q.2 * uEmb k r (upperIn β q.1)) =
      pTop k r j (T q.2) * uEmb k r (upperIn β q.1)
    rw [← Matrix.mul_assoc, h]
  have e : (lmulM (rEl k r j β q₀) : Mt k r → Mt k r) = lmulM (uEmb k r (upperIn β q₀.1)) ∘ lmulM (pTop k r j q₀.2) :=
    funext fun x => Matrix.mul_assoc _ _ (Matrix.of x : Mat k r)
  rw [e, ← Measure.map_map (measurable_lmulM _) (measurable_lmulM _), h2, h1]
end GlobalTheory.Amp.StabHaar
