-- Prove2me | solution 1 for UpperTheory.Gal.TP.Skew.spacesEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:25.458937+00:00
-- url     : https://prove2.me/submissions/5d193370-b49c-4002-b4de-87728629a5d8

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
open GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace UpperTheory.Gal.TP.Skew
theorem _root_.solution (h₁ : LineEx) (h₂ : PosEx) (h₃ : StdHerm) (h₄ : LineSkew) : SpacesEx := by
  intro F E _ _ _ _ _ σ hc hu
  obtain ⟨δ, 𝔞, hl⟩ := h₁ F E σ hc hu
  obtain ⟨emb, hp⟩ := h₂ F E σ hc δ hl.ne hl.skew
  exact ⟨δ, 𝔞, emb, hl, hp, fun B e1 e2 => ⟨h₃ F E σ hc B e2, h₄ F E σ δ 𝔞 hl B (e1 ▸ hp) e2⟩⟩
end UpperTheory.Gal.TP.Skew
