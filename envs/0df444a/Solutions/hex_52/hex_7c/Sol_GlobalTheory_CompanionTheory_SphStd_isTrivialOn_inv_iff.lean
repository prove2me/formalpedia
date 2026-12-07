-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphStd.isTrivialOn_inv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:22.366877+00:00
-- url     : https://prove2.me/submissions/11884357-3458-4b9e-aeb4-0c2f53654b2f

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphStd
namespace GlobalTheory.CompanionTheory.SphStd
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : AddChar F Circle) (n : ℤ) :
    IsTrivialOn ψ⁻¹ n ↔ IsTrivialOn ψ n := by
  constructor
  · intro h x hx
    have h1 := h (-x) (neg_mem hx)
    rwa [AddChar.inv_apply, neg_neg] at h1
  · intro h x hx
    rw [AddChar.inv_apply]
    exact h (-x) (neg_mem hx)
end GlobalTheory.CompanionTheory.SphStd
