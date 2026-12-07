-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTorusVanishing.mem_of_ord_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:33:46.180784+00:00
-- url     : https://prove2.me/submissions/f4cdf271-fbb1-4a26-aaa0-8b3cb17065f3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTorusVanishing
theorem _root_.solution {a : Fˣ} (h : 0 ≤ ord (a : F)) : (a : F) ∈ 𝒪[F] :=
  mem_valBall_zero_iff.1 ((mem_valBall_iff_le_ord a.ne_zero).2 h)
end GlobalTheory.CompanionTheory.RankinTorusVanishing
