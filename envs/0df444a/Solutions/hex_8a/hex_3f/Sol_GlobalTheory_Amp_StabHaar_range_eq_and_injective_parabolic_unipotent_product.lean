-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.range_eq_and_injective_parabolic_unipotent_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:03.391136+00:00
-- url     : https://prove2.me/submissions/eb03d691-20fb-4900-8dc2-b8f941033492

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_99.hex_a6.Thm_GlobalTheory_Amp_StabHaar_pTop_conj
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_Amp_StabHaar_measurable_uIn
import Theorems.hex_9d.hex_14.Thm_GlobalTheory_Amp_StabHaar_measurable_pTop
import Theorems.hex_8e.hex_e0.Thm_GlobalTheory_Amp_StabHaar_pTop_inj
import Theorems.hex_29.hex_3d.Thm_GlobalTheory_Amp_StabHaar_isUnit_uIn
import Theorems.hex_d7.hex_19.Thm_GlobalTheory_Amp_StabHaar_measurable_mul
import Theorems.hex_10.hex_85.Thm_GlobalTheory_Amp_StabHaar_measurable_rEl
import Theorems.hex_e4.hex_53.Thm_P2M_GlobalTheory_Amp_StabHaar_measurable_rEl__a8e32f0d7b55
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HaarInversion_measurable_invM
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_SgInf_measurable_invM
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
set_option synthInstance.maxSize 1024
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {β : Fin r → ℕ} (hβ : ∀ a b : Fin r, j ≤ b.val → (β a = β b ↔ j ≤ a.val)) :
    lebR0 k r j β = (volume : Measure ((UTin β → ℂ) × PTop k r j)).map fun q =>
      (Matrix.of.symm (pTop k r j q.2 * uEmb k r (upperIn β q.1)) : Mt k r) := by
  choose T hT h using pTop_conj (k := k) hβ
  have hemb : MeasurableEmbedding fun q : PTop k r j => (Matrix.of.symm (pTop k r j q) : Mt k r) :=
    measurable_pTop.measurableEmbedding (Matrix.of.symm.injective.comp pTop_inj)
  have hm : Measurable (Function.uncurry T) := by
    rw [← hemb.measurable_comp_iff]
    have : ((fun q : PTop k r j => (Matrix.of.symm (pTop k r j q) : Mt k r)) ∘ Function.uncurry T) =
        fun q => Matrix.of.symm (rEl k r j β q * (uEmb k r (upperIn β q.1))⁻¹) := by
      funext q
      rw [rEl, h, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_uIn β q.1)]
      rfl
    rw [this]
    exact measurable_mul (measurable_rEl β) (measurable_invM.comp ((measurable_uIn β).comp measurable_fst))
  have hs : MeasurePreserving (fun q : (UTin β → ℂ) × PTop k r j => (id q.1, T q.1 q.2)) volume volume :=
    (MeasurePreserving.id volume).skew_product hm (Filter.Eventually.of_forall fun x => (hT x).map_eq)
  rw [← hs.map_eq, Measure.map_map (measurable_rEl' β) hs.measurable, lebR0]
  congr 1
  funext q
  exact congrArg Matrix.of.symm (h q.1 q.2)
end GlobalTheory.Amp.StabHaar
