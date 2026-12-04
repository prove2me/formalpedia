-- Prove2me | solution 1 for GlobalTheory.Chain.IoLift.CoverKernel.pairSum_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:19.376487+00:00
-- url     : https://prove2.me/submissions/3715e268-f829-44e4-a545-74f5c4327d79

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory.RealPar.DerivedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.CoverKernel
variable {p q r s : ℕ}
namespace GlobalTheory.Chain.IoLift.CoverKernel
theorem _root_.solution {U Y Z₁ Z₂ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    [NormedAddCommGroup Z₁] [InnerProductSpace ℂ Z₁] [NormedAddCommGroup Z₂] [InnerProductSpace ℂ Z₂]
    (B₁ : U →ₗ[ℂ] Y →ₛₗ[starRingEnd ℂ] Z₁) (B₂ : U →ₗ[ℂ] Y →ₛₗ[starRingEnd ℂ] Z₂) (P : U) (y : Y) :
    pairSum B₁ B₂ P y = WithLp.toLp 2 (B₁ P y, B₂ P y) := rfl
end GlobalTheory.Chain.IoLift.CoverKernel
