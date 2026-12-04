-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.galIso_tildeMap_tildeFrobSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:16:50.267686+00:00
-- url     : https://prove2.me/submissions/619be0fd-68fd-4689-99c8-d0070bf3628c

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_65.hex_53.Thm_GroundTheory_PAdicHodge_WittTilt_galIso_tildeMap_tildeFrob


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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : (𝓣).RobbaTilde) :
    (galIso σ).tildeMap ((frob ℂ_[p] p).tildeFrobSymm x) =
      (frob ℂ_[p] p).tildeFrobSymm ((galIso σ).tildeMap x) := by
  have hinj : Function.Injective (frob ℂ_[p] p).tildeFrob :=
    Function.LeftInverse.injective (frob ℂ_[p] p).tildeFrobSymm_tildeFrob
  apply hinj
  rw [← galIso_tildeMap_tildeFrob, TeichLift.TeichFrob.tildeFrob_tildeFrobSymm,
    TeichLift.TeichFrob.tildeFrob_tildeFrobSymm]
end GroundTheory.PAdicHodge.WAEval
