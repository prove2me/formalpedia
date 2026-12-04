-- Prove2me | solution 1 for period_ring_base.toZModPow_kummerC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:16.845981+00:00
-- url     : https://prove2.me/submissions/8f94f4a5-e412-45be-8c04-84aedb849020

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective
import Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_galCp_apply
import Theorems.hex_e3.hex_9c.Thm_GroundTheory_PAdicHodge_galCp_coe
import Theorems.hex_8c.hex_b6.Thm_GroundTheory_PAdicHodge_gal_smul_untilt_iterate_of_eq_mul
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
variable {l : ℕ} [Fact l.Prime]
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
namespace period_ring_base
theorem _root_.solution (m : ℕ) {g h : GQ l} {z : PadicAlgCl l}
    (hz : (z : ℂ_[l]) = ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l])) (hgh : h z = g z) :
    PadicInt.toZModPow m (kummerC (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one (toBot h)) =
      PadicInt.toZModPow m (kummerC (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one (toBot g)) := by
  have e : ∀ σ : GQ l, (toBot σ) • ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) =
      ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) *
        ((PreTilt.untilt (φi^[m] (epsilon l)) : normInteger ℂ_[l]) : ℂ_[l]) ^
          (PadicInt.toZModPow m (kummerC (untilt_epsilon (p := l)) untilt_frobeniusEquiv_symm_epsilon_ne_one
            (toBot σ))).val := fun σ =>
    gal_smul_untilt_iterate_of_eq_mul untilt_epsilon
      (tiltGal_eq_mul_epsPow untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one pFlat_ne_zero
        gal_smul_coe_untilt_pFlat (toBot σ)) m
  have hs : ∀ σ : GQ l, (toBot σ) • ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) =
      ((σ z : PadicAlgCl l) : ℂ_[l]) := fun σ => by
    rw [← hz, ← galCp_apply, galCp_coe]
    rfl
  have hπ0 : ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) ≠ 0 := by
    intro h0
    have hπ : ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) ^ l ^ m = (l : ℂ_[l]) := by
      rw [← SubmonoidClass.coe_pow, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, coe_untilt_pFlat]
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)] at hπ
    exact natCast_p_ne_zero_cp (p := l) hπ.symm
  have h2 := (e h).symm.trans ((hs h).trans (hgh ▸ (hs g).symm |>.trans (e g)))
  have h3 := mul_left_cancel₀ hπ0 h2
  have hprim : IsPrimitiveRoot ((PreTilt.untilt (φi^[m] (epsilon l)) : normInteger ℂ_[l]) : ℂ_[l]) (l ^ m) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.2
      (isPrimitiveRoot_untilt_iterate untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one m)
  exact ZMod.val_injective _ (hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h3)
end period_ring_base
