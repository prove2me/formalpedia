-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceEstimates.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:18:49.404155+00:00
-- url     : https://prove2.me/submissions/21b19fc5-cf3a-49b7-87eb-923363b7dbb0

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_96.hex_3d.Thm_Formalism_MainNotions_RadialRuleConsequences_Adm_of
import Theorems.hex_a4.hex_02.Thm_Formalism_MainNotions_RadialChainStatements_Adm_of
import Theorems.hex_fd.hex_d7.Thm_Formalism_MainNotions_HereditaryPositivity_Adm_of
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_OnePlaceEstimates_Adm_of
import Theorems.hex_1f.hex_22.Thm_Formalism_MainNotions_BlockEstimateTheorem_Adm_of
import Theorems.hex_98.hex_5a.Thm_Formalism_MainNotions_RadialRules_Adm_of
import Theorems.hex_8b.hex_6b.Thm_Formalism_MainNotions_RadialRuleConsequences_Rest_of
import Theorems.hex_dd.hex_b6.Thm_Formalism_MainNotions_RadialChainStatements_Rest_of
import Theorems.hex_30.hex_af.Thm_Formalism_MainNotions_HereditaryPositivity_Rest_of
import Theorems.hex_65.hex_d6.Thm_Formalism_MainNotions_BlockEstimateTheorem_Rest_of
import Theorems.hex_15.hex_41.Thm_Formalism_MainNotions_OnePlaceEstimates_Rest_of
import Theorems.hex_32.hex_56.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_Adm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace OnePlaceEstimates
theorem _root_.solution (Gm : HereditaryPositivity.GM) (Ks : ℕ) (C0 CA E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq : ℝ) (hCo : 0 < Co)
    (h25 : ChoiceOfModulusAndDiscriminant.FamilyTargetsAtConstants Fm CB) (h07c : RadialRuleConsequences.ConclusionF2 Fm C0 CA) (h07b : HereditaryPositivity.OrbitValuationBound Fm Gm Ks E₀ Eg E₁ E₂ E₃)
    (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂) (hd : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) c C₁)
    (h71 : ∀ x (i : Fm.Ix x), PX.LettersOnCells (Fm.D x i) CB)
    (hs : ∀ x (i : Fm.Ix x), PX.shortGrids (Fm.D x i) Gm CB Ss C₃)
    (h3d : ∀ x (i : Fm.Ix x), PX.s3d0 (Fm.D x i) Ch Cg Cq) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    OnePlaceEstimates.AdmF Fm Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq := by
  have hA : ∀ x (i : Fm.Ix x),
      OnePlaceEstimates.admitted (Fm.D x i) Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq := fun x i =>
    OnePlaceEstimates.Adm_of _ Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Cg Cq (h25 x i) (h07c x i)
      ⟨h07b.1 x i, h07b.2.1 x i, h07b.2.2.1 x i, h07b.2.2.2 x i⟩
      (OnePlaceEstimates.Rest_of _ Gm Ss C₃ hCo hX (hd x i) (h71 x i) (hs x i) hL) (h3d x i)
  exact ⟨fun x i => (hA x i).1,
    fun x i => (hA x i).2.1,
    fun x i => (hA x i).2.2.1,
    fun x i => (hA x i).2.2.2.1,
    fun x i => (hA x i).2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun x i => (hA x i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
end OnePlaceEstimates
end Formalism.MainNotions
