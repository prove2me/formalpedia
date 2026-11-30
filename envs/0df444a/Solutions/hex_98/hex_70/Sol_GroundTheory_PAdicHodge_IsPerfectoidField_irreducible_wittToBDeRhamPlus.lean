-- Prove2me | solution 1 for GroundTheory.PAdicHodge.IsPerfectoidField.irreducible_wittToBDeRhamPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T10:13:49.136081+00:00
-- url     : https://prove2.me/submissions/373ced40-e23f-46f2-a065-bdf4d41e64f5

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Theorems.hex_63.hex_e5.Thm_GroundTheory_PAdicHodge_irreducible_wittToBDeRhamPlus
import Theorems.hex_f0.hex_af.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_frobenius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger K) p)
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔹" => BDeRhamPlus (normInteger K) p
variable {p}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.IsPerfectoidField
theorem _root_.solution {ξ : 𝕎𝒪♭} (hξ : RingHom.ker θ = span {ξ}) :
    Irreducible (wittToBDeRhamPlus 𝒪 p ξ) :=
  GroundTheory.PAdicHodge.irreducible_wittToBDeRhamPlus hξ (mem_nonZeroDivisors_of_ker_eq_span hξ)
    (surjective_frobenius p) (isField_away p)
end GroundTheory.PAdicHodge.IsPerfectoidField
