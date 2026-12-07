-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:29.318975+00:00
-- url     : https://prove2.me/submissions/b0e5fd47-5f90-4d80-b08f-175ad8b3f381

import Mathlib
import Definitions.hex_a7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstant
import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_61.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5e.hex_3b.Thm_GlobalTheory_SchrSmall_schr_eventually_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (v : Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ →
    ∀ φ ∈ SB (κ → Fv F v), ∀ᶠ w in nhds (0 : (κ → Fv F v) × (κ → Fv F v)), schr ψ w φ = φ := by
  first | exact @GlobalTheory.SchrSmall.schr_eventually_eq | exact GlobalTheory.SchrSmall.schr_eventually_eq | (intros; apply GlobalTheory.SchrSmall.schr_eventually_eq <;> assumption)
end _root_.GlobalTheory.T
