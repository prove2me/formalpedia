-- Prove2me | solution 1 for GlobalTheory.SchrodTheta.HasTheta.thetaSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:22.497744+00:00
-- url     : https://prove2.me/submissions/b0eca2ed-7ebc-40bf-aca3-00bc4540ad0f

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraExtra
import Definitions.hex_72.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureSumZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SchrodTheta
variable {F : Type} [Field F] [NumberField F]
variable {W : Type} [AddCommGroup W] [Module (AF F) W] {B : W → W → AF F} {κ : Type} [Fintype κ]
  (co : Darboux B κ) (ψ : AddChar (AF F) ℂ)
variable {co ψ}
namespace GlobalTheory.SchrodTheta
namespace HasTheta
theorem _root_.solution {Φ : (κ → AF F) → ℂ} {f : W → ℂ} (h : HasTheta co ψ Φ f) (x : W) :
    thetaSum F (co.rho ψ x Φ) = f x :=
  (h x).tsum_eq
end HasTheta
end GlobalTheory.SchrodTheta
