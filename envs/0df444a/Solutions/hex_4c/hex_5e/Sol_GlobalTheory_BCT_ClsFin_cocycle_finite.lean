-- Prove2me | solution 1 for GlobalTheory.BCT.ClsFin.cocycle_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:41.248177+00:00
-- url     : https://prove2.me/submissions/b0c762b3-5411-49cc-8d7a-d7eb9ab4fabc

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_85.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFields
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebra
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Theorems.hex_b4.hex_37.Thm_GlobalTheory_BCT_ClsFin_cocycle_finite_comm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClsFin
variable {G : Type} [Group G]
namespace GlobalTheory.BCT.ClsFin
theorem _root_.solution {T : Subgroup G} (hT : SqFin T) (τ : G →* G) (hτ : ∀ t ∈ T, τ t ∈ T) :
    ∃ F : Set G, F.Finite ∧ ∀ t ∈ T, t * τ t = 1 → ∃ f ∈ F, ∃ s ∈ T, t = s⁻¹ * f * τ s := by
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1 }
  obtain ⟨F, hF, h⟩ := cocycle_finite_comm hT.2.1 hT.2.2
    ((τ.comp T.subtype).codRestrict T fun t => hτ _ t.2)
  refine ⟨Subtype.val '' F, hF.image _, fun t ht h1 => ?_⟩
  obtain ⟨f, hf, s, e⟩ := h ⟨t, ht⟩ (Subtype.ext h1)
  exact ⟨f, ⟨f, hf, rfl⟩, s, s.2, congrArg Subtype.val e⟩
end GlobalTheory.BCT.ClsFin
