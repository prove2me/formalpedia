-- Prove2me | solution 2 for UpperTheory.V.Af.IsAdOf.of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:44:13.566795+00:00
-- url     : https://prove2.me/submissions/5cb01fc9-6d62-4887-bfbc-c99fc7194f88

import Mathlib
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CongruenceNumberRankThree
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Theorems.hex_8b.hex_38.Thm_UpperTheory_V_Af_restrictScalarsHom_surjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F₀ F₁ Ω : Type} [Field F₀] [Field F₁] [Field Ω] [Algebra F₀ F₁] [Algebra F₀ Ω] [Algebra F₁ Ω]
  [IsScalarTower F₀ F₁ Ω]
namespace UpperTheory.V.Af
namespace IsAdOf
theorem _root_.solution (h : Function.Surjective (algebraMap F₀ F₁)) {F k : Type} [Field F] [Algebra F₀ F] [Algebra F₁ F]
    [Algebra F Ω] [IsScalarTower F₀ F Ω] [IsScalarTower F₁ F Ω] [Field k] {n : ℕ} {r : G F Ω →* GL (Fin n) k}
    {μ : G F Ω →* kˣ} {ρ : Representation k (G F₀ Ω) (Matrix (Fin n) (Fin n) k)} (H : IsAdOf r μ ρ) :
    IsAdOf (F₀ := F₁) r μ (ρ.comp (AlgEquiv.restrictScalarsHom F₀ : G F₁ Ω →* G F₀ Ω)) := by
  obtain ⟨c, P, hj, h1, h2, h3⟩ := H
  obtain ⟨c', rfl⟩ := restrictScalarsHom_surjective (Ω := Ω) h c
  refine ⟨c', P, hj, fun s s' e => h1 s s' ?_, fun s X => h2 s X, h3⟩
  exact AlgEquiv.ext fun x => AlgEquiv.congr_fun e x
end IsAdOf
end UpperTheory.V.Af
