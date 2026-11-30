-- Prove2me | solution 1 for GroundTheory.PAdicHodge.level_eq_zero_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:51.616168+00:00
-- url     : https://prove2.me/submissions/8db41bb0-af5f-4952-85f4-027de6153a46

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_37.hex_46.Thm_GroundTheory_PAdicHodge_mem_fil_succ_of_invariant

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
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : 𝔹dR} (hx : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x)
    {i : ℤ} (hi : x ∈ Fil i) (hi' : x ∉ Fil (i + 1)) : i = 0 := by
  by_contra h
  exact hi' (mem_fil_succ_of_invariant K h hi hx)
end GroundTheory.PAdicHodge
