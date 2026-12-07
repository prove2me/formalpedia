-- Prove2me | solution 2 for Formalism.L2.NG.satAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:11:50.492003+00:00
-- url     : https://prove2.me/submissions/655f7413-bef6-4e8f-9c7c-7f128220492e

import Definitions.hex_70.hex_1f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAutLoc
import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_f6.hex_c4.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsRowLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2 Formalism.L2.NG
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable {L n}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (π : AutRep L n) {v : HeightOneSpectrum (𝓞 L⁺)} {w : HeightOneSpectrum (𝓞 L)} (Dv : InertDatum L n v w)
    (α : Fin (n / 2) → ℂ) : SatAt π Dv α ↔ SatAtS π.S Dv α := by 
  exact Iff.rfl
