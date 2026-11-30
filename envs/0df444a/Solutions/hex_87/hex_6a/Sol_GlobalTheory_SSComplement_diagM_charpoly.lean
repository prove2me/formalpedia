-- Prove2me | solution 1 for GlobalTheory.SSComplement.diagM_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:55:59.173196+00:00
-- url     : https://prove2.me/submissions/8ce267b4-d009-4e06-a8ac-d0815b6655b4

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SSComplement
variable {Γ k : Type} [Group Γ] [Field k]
namespace GlobalTheory.SSComplement
theorem _root_.solution {t : ℕ} (χ : Fin t → Γ →* kˣ) (g : Γ) :
    (diagM χ g).charpoly = ∏ c, (X - C ((χ c g : kˣ) : k)) :=
  Matrix.charpoly_diagonal _
end GlobalTheory.SSComplement
