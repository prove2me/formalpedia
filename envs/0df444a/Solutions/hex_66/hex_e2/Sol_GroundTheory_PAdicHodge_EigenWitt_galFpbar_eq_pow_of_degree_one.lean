-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.galFpbar_eq_pow_of_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:39.925388+00:00
-- url     : https://prove2.me/submissions/678576cd-2de8-4a90-ac13-f1ff18d19eb8

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
import Theorems.hex_58.hex_e6.Thm_GroundTheory_PAdicHodge_EigenWitt_galFlat_eq_pow
import Theorems.hex_1b.hex_dd.Thm_GroundTheory_PAdicHodge_EigenWitt_mem_unramifiedRoots_of_pow_eq_one
import Theorems.hex_d7.hex_b7.Thm_GroundTheory_LocalField_unramifiedDegree_eq_ofAdd_one_iff
import Theorems.hex_12.hex_5d.Thm_GroundTheory_PAdicHodge_EigenWitt_fpbarToPreTilt_galFpbar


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
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution {σ : Gal(PadicAlgCl p/L)}
    (hσ : unramifiedDegree L (PadicAlgCl p) σ = Multiplicative.ofAdd 1) (a : Fpbar p) :
    galFpbar σ a = a ^ Nat.card 𝓀[L] := by
  apply fpbarToPreTilt_injective
  obtain ⟨n, hn, hx⟩ := fpbarToPreTilt_pow_eq_self a
  rw [fpbarToPreTilt_galFpbar, map_pow]
  exact galFlat_eq_pow hn Nat.card_pos (fun ζ hζ =>
    (unramifiedDegree_eq_ofAdd_one_iff σ).1 hσ ζ (mem_unramifiedRoots_of_pow_eq_one hn hζ)) hx
end GroundTheory.PAdicHodge.EigenWitt
