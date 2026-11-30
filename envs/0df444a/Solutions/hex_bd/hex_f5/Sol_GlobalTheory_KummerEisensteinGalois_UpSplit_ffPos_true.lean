-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:52.005329+00:00
-- url     : https://prove2.me/submissions/d13f16fb-821a-4d74-bee9-d3d7ed43e431

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.UpSplit
theorem _root_.solution (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K) (n : ℕ) :
    ffPos N p m k ψ x t ζ true n = ∑ d ∈ n.divisors, if ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0 := by
  simp [ffPos, ffTerm]
end GlobalTheory.KummerEisensteinGalois.UpSplit
