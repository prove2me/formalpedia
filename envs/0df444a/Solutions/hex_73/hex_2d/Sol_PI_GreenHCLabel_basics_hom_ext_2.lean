-- Prove2me | solution 2 for PI.GreenHCLabel.basics_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:48:53.128148+00:00
-- url     : https://prove2.me/submissions/f0bc5aae-2218-45a1-ad48-282607cee49f

import Mathlib
import Definitions.hex_40.hex_69.Def_Formalism_PadicSubsetSums_CentralIdempotents_IsConstituent
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_57.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_SupportExistsOf
import Definitions.hex_ee.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HarishChandraLabels_Basics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES CategoryTheory Polynomial
noncomputable section
open PI PI.GreenHCLabel
variable {Γ : Type} [Group Γ]
theorem solution {σ τ : FDRep ℂ Γ} {f h : σ ⟶ τ} (e : basicsLin f = basicsLin h) : f = h := by 
  first | (apply Subtype.ext; assumption) | (ext; simp_all) | (ext _; simp_all) | (ext _ _; simp_all) | (apply Subtype.ext; ext; simp_all)
