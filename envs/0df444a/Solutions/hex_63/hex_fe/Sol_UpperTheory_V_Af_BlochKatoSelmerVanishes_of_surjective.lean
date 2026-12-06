-- Prove2me | solution 1 for UpperTheory.V.Af.BlochKatoSelmerVanishes.of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:41.31731+00:00
-- url     : https://prove2.me/submissions/36ef4a26-d3c6-4163-a377-81ca59eef149

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Theorems.hex_07.hex_42.Thm_UpperTheory_V_Af_continuous_restrictScalarsHom
import Theorems.hex_8b.hex_38.Thm_UpperTheory_V_Af_restrictScalarsHom_surjective
import Theorems.hex_8c.hex_c7.Thm_UpperTheory_V_Af_IsAdOf_of_surjective
import Theorems.hex_ea.hex_ae.Thm_UpperTheory_V_Af_IsBK_of_surjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F₀ F₁ Ω : Type} [Field F₀] [Field F₁] [Field Ω] [Algebra F₀ F₁] [Algebra F₀ Ω] [Algebra F₁ Ω]
  [IsScalarTower F₀ F₁ Ω]
variable [NumberField F₀] [NumberField F₁] {l : ℕ} [Fact l.Prime]
  {C V : Type} [CommRing C] [Algebra ℚ_[l] C] [AddCommGroup V] [Module C V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] C V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul C V]
namespace UpperTheory.V.Af
namespace BlochKatoSelmerVanishes
theorem _root_.solution (h : Function.Surjective (algebraMap F₀ F₁)) {ρ : Representation C (G F₀ Ω) V}
    (H : BlochKatoSelmerVanishes l (ρ.comp (AlgEquiv.restrictScalarsHom F₀ : G F₁ Ω →* G F₀ Ω))) : BlochKatoSelmerVanishes l ρ := by
  intro c hc hbk
  obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 (H _
    ⟨hc.1.comp (continuous_restrictScalarsHom F₀ F₁ Ω), fun g g' => hc.2 (g.restrictScalars F₀) (g'.restrictScalars F₀)⟩
    (hbk.of_surjective h))
  refine (mem_coboundaries1 _ _).2 ⟨m, fun g => ?_⟩
  obtain ⟨g', rfl⟩ := restrictScalarsHom_surjective (Ω := Ω) h g
  exact hm g'
end BlochKatoSelmerVanishes
end UpperTheory.V.Af
