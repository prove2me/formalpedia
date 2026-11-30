-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.gh_fromHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:49.389372+00:00
-- url     : https://prove2.me/submissions/80f8e250-7789-47da-bfd7-a21b0b26d2a0

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_2b.hex_88.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_smul_mem
import Theorems.hex_1d.hex_d1.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_smul_sMod_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (I : Ideal R) {k : K} {Y Z : Submodule R (Matrix m n K)} {r c : R}
    (h : ∀ z ∈ Z, r • z ∈ Y) (hk : algebraMap R K c * k = algebraMap R K r) :
    ∀ w ∈ I • sMod k Z, c • w ∈ I • Y :=
  fun _ hw => gh_smul_mem I c (gh_smul_sMod_mem h hk) hw
end Formalism.L2.PairingIndexBounds.Rec
