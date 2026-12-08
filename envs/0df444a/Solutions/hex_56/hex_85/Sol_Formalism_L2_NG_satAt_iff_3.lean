-- Prove2me | solution 3 for Formalism.L2.NG.satAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:09.723478+00:00
-- url     : https://prove2.me/submissions/0f02e46f-351a-44c7-ae5f-910f5db60b4c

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold SatAt; try unfold SatAtS; first | tauto | simp_all | grind | aesop)
