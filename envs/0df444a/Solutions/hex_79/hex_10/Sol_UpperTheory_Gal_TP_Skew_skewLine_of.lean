-- Prove2me | solution 1 for UpperTheory.Gal.TP.Skew.skewLine_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:28.657569+00:00
-- url     : https://prove2.me/submissions/c5dbbfd2-b440-4417-b252-d1c7a77d9561

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_a3.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CartanIdeles_SpacesExOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TP UpperTheory.Gal.TP.Skew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace UpperTheory.Gal.TP.Skew
theorem _root_.solution (h₁ : SpacesEx) (h₂ : BaseEx) : SkewLine := by
  intro F E _ _ _ _ _ σ hc hu
  obtain ⟨δ, 𝔞, emb, hl, hp, h⟩ := h₁ F E σ hc hu
  obtain ⟨B, e1, -, -, e2, e3, e4⟩ := h₂ F E σ hc emb 0 0
  exact ⟨B, δ, 𝔞, hl, e1 ▸ hp, e2, e3, e4 hu, h B e1 e2⟩
end UpperTheory.Gal.TP.Skew
