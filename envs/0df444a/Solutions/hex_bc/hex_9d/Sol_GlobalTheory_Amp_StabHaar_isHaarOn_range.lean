-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.isHaarOn_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:47.012423+00:00
-- url     : https://prove2.me/submissions/97a91632-1461-4ecd-bf26-3cc3c87085ce

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_e9.hex_d1.Thm_GlobalTheory_Amp_StabHaar_rEl_inj
import Theorems.hex_10.hex_85.Thm_GlobalTheory_Amp_StabHaar_measurable_rEl
import Theorems.hex_95.hex_b7.Thm_GlobalTheory_Amp_StabHaar_lebesgue_left_mul_invariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
    IsHaarOn (Set.range (rEl k r j β)) (lebR0 k r j β) := by
  have hemb : MeasurableEmbedding fun q => (Matrix.of.symm (rEl k r j β q) : Mt k r) :=
    (measurable_rEl β).measurableEmbedding (Matrix.of.symm.injective.comp (rEl_inj β))
  refine ⟨hemb.sigmaFinite_map, ?_, ?_, ?_⟩
  · rw [lebR0, Ne, Measure.map_eq_zero_iff hemb.measurable.aemeasurable]
    haveI : (volume : Measure ((UTin β → ℂ) × PTop k r j)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact NeZero.ne _
  · rw [lebR0, hemb.map_apply]
    convert measure_empty (μ := (volume : Measure ((UTin β → ℂ) × PTop k r j)))
    exact Set.eq_empty_of_forall_notMem fun q hq => hq ⟨q, rfl⟩
  · rintro _ ⟨q, rfl⟩
    exact lebesgue_left_mul_invariant hβ q
end GlobalTheory.Amp.StabHaar
