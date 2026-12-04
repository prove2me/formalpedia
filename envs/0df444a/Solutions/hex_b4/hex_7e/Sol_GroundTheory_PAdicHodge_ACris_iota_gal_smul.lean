-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iota_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:09:30.925436+00:00
-- url     : https://prove2.me/submissions/abbddb90-4f8e-42d3-a3c2-b5f9c664c835

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_c4.hex_0a.Thm_GroundTheory_PAdicHodge_ACris_iotaM_gal_smul
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947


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
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : ACris ℂ_[p] p) :
    iota ℂ_[p] p (σ • x) = σ • iota ℂ_[p] p x := by
  rw [gal_smul_def, gal_smul_bdR_def]
  refine IsPerfectoidField.evalB_ext (K := ℂ_[p]) (p := p) fun m => ?_
  rw [evalB_galBdRHom]
  change _root_.AdicCompletion.evalₐ (kerAway ℂ_[p] p) m (iota ℂ_[p] p (galCris σ x)) =
    galQuot σ m (_root_.AdicCompletion.evalₐ (kerAway ℂ_[p] p) m (iota ℂ_[p] p x))
  rw [evalₐ_iota, evalₐ_iota]
  have h := congrArg (fun F => ((F x : acrisQ ℂ_[p] p m) : 𝔸 ⧸ kerAway ℂ_[p] p ^ m))
    (iotaM_gal_smul σ m)
  exact h
end GroundTheory.PAdicHodge.ACris
