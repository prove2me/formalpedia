-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.bCrisPlus_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:53:40.676608+00:00
-- url     : https://prove2.me/submissions/79840407-fd95-475f-814b-a98fb20547cc

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_45.hex_5d.Thm_GroundTheory_PAdicHodge_ACris_mem_unramifiedClosure_of_iotaPlus_eq
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_47.hex_71.Thm_GroundTheory_PAdicHodge_bDeRhamPlus_fixed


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : BCrisPlus ℂ_[p] p) (hx : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x) :
    ∃ k ∈ maxUnramified p K, iotaPlus ℂ_[p] p x = algClToBdR p k := by
  obtain ⟨k, hk⟩ := bDeRhamPlus_fixed K (iotaPlus ℂ_[p] p x) fun σ => by
    rw [← iotaPlus_gal_smul, hx σ]
  exact ⟨k, ⟨k.2, mem_unramifiedClosure_of_iotaPlus_eq hk.symm⟩, hk.symm⟩
end GroundTheory.PAdicHodge.ACris
