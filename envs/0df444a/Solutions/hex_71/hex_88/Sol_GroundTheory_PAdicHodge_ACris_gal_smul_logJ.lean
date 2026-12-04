-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.gal_smul_logJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:14.70857+00:00
-- url     : https://prove2.me/submissions/7e35e02f-5ee0-4457-a0e5-e97b4107065a

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_95.hex_1d.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_galCris
import Theorems.hex_61.hex_60.Thm_GroundTheory_PAdicHodge_ACris_coe_galZero
import Theorems.hex_41.hex_51.Thm_GroundTheory_PAdicHodge_ACris_coe_logTermJ
import Theorems.hex_96.hex_d6.Thm_GroundTheory_PAdicHodge_ACris_galCris_of
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_89.hex_4c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_zero_def
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_e4.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_logJ_eq_of_isAdicSum
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) {x : AInf ℂ_[p] p} (hx : x ∈ pdIdeal ℂ_[p] p)
    (hσx : σ • x ∈ pdIdeal ℂ_[p] p) : σ • logJ hx = logJ hσx := by
  rw [gal_smul_def]
  refine (logJ_eq_of_isAdicSum (((isAdicSum_logJ hx).map (galCris σ) (span_p_le_comap_galCris σ)).congr
    fun n => ?_)).symm
  rw [logTermJA, logTermJA, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, galCris_of]
  refine congrArg (AdicCompletion.of _ _) (Subtype.ext ?_)
  rw [gal_smul_zero_def, coe_galZero, coe_logTermJ, coe_logTermJ, map_mul, map_mul, map_pow, map_neg,
    map_one, map_natCast, galAway_dpow]
end GroundTheory.PAdicHodge.ACris
