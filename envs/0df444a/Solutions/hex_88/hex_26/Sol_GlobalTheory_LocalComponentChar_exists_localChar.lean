-- Prove2me | solution 1 for GlobalTheory.LocalComponentChar.exists_localChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:42:55.679298+00:00
-- url     : https://prove2.me/submissions/315b5c0c-5845-44a5-b355-29bdb0302f81

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalComponentAdelicAddChar
import Theorems.hex_a8.hex_00.Thm_GlobalTheory_LocalComponentChar_continuous_singleV
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_LocalComponentChar_index_intV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.LocalComponentChar
namespace GlobalTheory.LocalComponentChar
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ v : HeightOneSpectrum (𝓞 F), LocalAdditiveCharacterDual.IndexFinite F ψ v → ∃ χ : AddChar (Fv F v) ℂ, PlaceSplittingTypes.IsLocalChar F v χ ∧ ∀ t, χ t = psiV F ψ v t := by
  intro F _ _ ψ hψ v hfin
  refine ⟨⟨psiV F ψ v, LocalAdditiveCharacterDual.psiV_zero F ψ v, LocalAdditiveCharacterDual.psiV_add F ψ v⟩, ⟨?_, fun t => hψ.2.1 _, ?_⟩,
    fun _ => rfl⟩
  · have h2 : Continuous fun x : Fv F v => pairA F 0 (singleV F v x) :=
      Continuous.prodMk continuous_const (continuous_singleV F v)
    exact hψ.1.comp h2
  · by_contra h
    push Not at h
    have htop : LocalAdditiveCharacterDual.psiDual F ψ v = ⊤ := by
      rw [eq_top_iff]
      intro t _ s _
      exact h _
    apply hfin.1
    rw [htop, AddSubgroup.relIndex_top_right]
    exact index_intV F v
end GlobalTheory.LocalComponentChar
