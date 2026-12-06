-- Prove2me | solution 2 for GlobalTheory.SteepMult.CasDom.tAct_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:43:58.087157+00:00
-- url     : https://prove2.me/submissions/67196465-02fb-421b-a1f2-fa4be456cade

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_SteepMult_isUnitary_tAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.SteepMult.CasDom
theorem _root_.solution (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) {a b : Ix R S} (hab : sameBlock a b) (Ψ Φ : (Fin k → NC R S) → W) :
    formT k B (tAct k actW (Eab a b) Ψ) Φ = formT k B Ψ (tAct k actW (Eab b a) Φ) :=
  (isUnitary_tAct R S k W actW B hU).2.2 a b hab Ψ Φ
end GlobalTheory.SteepMult.CasDom
