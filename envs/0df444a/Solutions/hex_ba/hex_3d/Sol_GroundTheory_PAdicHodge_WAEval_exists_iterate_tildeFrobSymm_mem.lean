-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.exists_iterate_tildeFrobSymm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:29:17.786777+00:00
-- url     : https://prove2.me/submissions/736bdb07-77bd-4af8-99dc-ee93c7050524

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_de.hex_22.Thm_GroundTheory_PAdicHodge_WAEval_tildeFrobSymm_mem_tildeDom
import Theorems.hex_2c.hex_89.Thm_GroundTheory_PAdicHodge_WAEval_iterate_tildeFrobSymm_ofRad
import Theorems.hex_2b.hex_62.Thm_GroundTheory_PAdicHodge_WAEval_exists_rpow_gt
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (x : (𝓣).RobbaTilde) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (frob ℂ_[p] p).tildeFrobSymm^[n] x ∈ tildeDom p := by
  obtain ⟨τ, y, rfl⟩ := (𝓣).exists_ofRad x
  obtain ⟨N, hN⟩ := exists_rpow_gt (p := p) τ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  obtain ⟨τ', y', h1, h2⟩ := iterate_tildeFrobSymm_ofRad N τ y
  rw [h1]
  have hmem : (𝓣).ofRad τ' y' ∈ tildeDom p := ⟨τ', by rw [h2]; exact hN, y', rfl⟩
  clear h1 h2 hn
  induction k with
  | zero => exact hmem
  | succ k ih => rw [Function.iterate_succ_apply']; exact tildeFrobSymm_mem_tildeDom ih
end GroundTheory.PAdicHodge.WAEval
