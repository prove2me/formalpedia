-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.TwGen.genSub_le_powSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:41:25.870918+00:00
-- url     : https://prove2.me/submissions/9e4298c6-5a9f-4647-8b5f-2b6bb91885fc

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_49.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIdealPowerLeSections
import Definitions.hex_ba.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMem
import Definitions.hex_08.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeIdealPower
import Theorems.hex_4c.hex_8a.Thm_GlobalTheory_CompanionTheory_GE_TwGen_genSub_le
import Theorems.hex_01.hex_e1.Thm_GlobalTheory_CompanionTheory_GE_TwGen_mem_twSecs_of_mem_twPow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
theorem solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {X : Scheme.{0}} [X.Over (Spec (.of A))] {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB)
    {P : X.Modules}, P.IsQuasicoherent → ∀ (n : ℤ) (m : ℕ) (c : Γ(GlobalTheory.twistZ P H n, ⊤)),
    c ∈ twPow I H n P m → genSub hH n c ≤ powSub I P m := by
  intro A _ _ I X _ H hH P _ n m c hc
  exact genSub_le hH (powSub I P m) n c (mem_twSecs_of_mem_twPow I H P n m hc)
