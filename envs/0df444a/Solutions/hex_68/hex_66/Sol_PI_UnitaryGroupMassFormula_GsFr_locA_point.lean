-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.locA_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:21.373456+00:00
-- url     : https://prove2.me/submissions/9bd861ea-de54-4f3e-b5ed-cfc23c5a0039

import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_74.hex_48.Thm_PI_UnitaryGroupMassFormula_GsFr_Am_fix
import Theorems.hex_b8.hex_80.Thm_PI_UnitaryGroupMassFormula_GsFr_Am_mulVec
import Theorems.hex_00.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_Phi_mulVec
import Theorems.hex_2c.hex_df.Thm_PI_UnitaryGroupMassFormula_GsFr_Wsp_smul
import Theorems.hex_1b.hex_d6.Thm_PI_UnitaryGroupMassFormula_GsFr_Wsp_sub
import Theorems.hex_e0.hex_17.Thm_PI_UnitaryGroupMassFormula_GsFr_X_mid
import Theorems.hex_4a.hex_bf.Thm_PI_UnitaryGroupMassFormula_GsFr_aps
import Theorems.hex_ea.hex_08.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_eI_mid
import Theorems.hex_ff.hex_07.Thm_PI_UnitaryGroupMassFormula_GsFr_bvec_esI_mid
import Theorems.hex_34.hex_9b.Thm_PI_UnitaryGroupMassFormula_GsFr_det_ne_of_G
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
import Theorems.hex_b2.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_l
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_28.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_l
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm
import Theorems.hex_fb.hex_55.Thm_PI_UnitaryGroupMassFormula_GsFr_inv_uh
import Theorems.hex_5a.hex_63.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_X
import Theorems.hex_b7.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_orth
import Theorems.hex_ad.hex_60.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_herm_l
import Theorems.hex_ea.hex_19.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_inWb
import Theorems.hex_d4.hex_8e.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_orth
import Theorems.hex_fc.hex_86.Thm_PI_UnitaryGroupMassFormula_GsFr_nz_unit
import Theorems.hex_38.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_omW_UW
import Theorems.hex_33.hex_a2.Thm_PI_UnitaryGroupMassFormula_GsFr_omW_ne
import Theorems.hex_26.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_perp_l
import Theorems.hex_4b.hex_6e.Thm_PI_UnitaryGroupMassFormula_GsFr_perp_r
import Theorems.hex_26.hex_14.Thm_PI_UnitaryGroupMassFormula_GsFr_phi_iso
import Theorems.hex_e9.hex_fe.Thm_PI_UnitaryGroupMassFormula_GsFr_phi_perp
import Theorems.hex_d0.hex_cf.Thm_PI_UnitaryGroupMassFormula_GsFr_posV
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem
import Theorems.hex_4d.hex_cd.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_of_mem
import Theorems.hex_10.hex_78.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_of_mid
import Theorems.hex_02.hex_24.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_self
import Theorems.hex_0b.hex_be.Thm_PI_UnitaryGroupMassFormula_GsFr_spa
import Theorems.hex_32.hex_1b.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_prW_X
import Theorems.hex_a0.hex_5d.Thm_PI_UnitaryGroupMassFormula_GsFr_uh_mul
import Theorems.hex_fd.hex_b7.Thm_PI_UnitaryGroupMassFormula_GsFr_uh_of_herm
import Theorems.hex_70.hex_a3.Thm_PI_UnitaryGroupMassFormula_GsFr_zhat_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (D0 : GfBaseD k r z z') {y : B.Mat k r} (hy : y ∈ B.GV k r) (hG : 0 < Gf k r z z' y) {t : ℝ} (ht : 0 < t)
    (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') :
    Hpk k r * (Am k r z z' D0.nu y)ᴴ * Hpk k r ∈ UWset k r z ∧
      Hpk k r * (Am k r z z' D0.nu y)ᴴ * Hpk k r * y ∈ gfSig D0 := by
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  have hd := det_ne_of_G hz hz' hG
  have hm : omW k r z z' y ∈ Wsp k r z := prW_mem hz _
  have hpos : 0 < (herm (Hpk k r) (omW k r z z' y) (omW k r z z' y)).re :=
    posV hz hm.1 hm.2 (omW_ne hz hz' hy hG)
  have he1 : herm (Hpk k r) (ev k r z z' y) (ev k r z z' y) = 1 := nz_unit hpos
  have heW : ev k r z z' y ∈ Wsp k r z := ⟨nz_inWb hm.1, by unfold ev; rw [nz_herm_l, hm.2, mul_zero]⟩
  have hΦW : ∀ u, Phi k r z z' y *ᵥ u ∈ Wsp k r z := fun u => by rw [Phi_mulVec]; exact prW_mem hz _
  have hK5 : ∀ u ∈ D0.U0, herm (Hpk k r) (Phi k r z z' y *ᵥ u) (ev k r z z' y) = 0 := fun u hu => by
    unfold ev; exact (nz_orth hpos _).2 (phi_perp hz hz' D0 hy hd hom' hu)
  set A := Am k r z z' D0.nu y with hA
  have hAu : ∀ u ∈ D0.U0, A *ᵥ u = Phi k r z z' y *ᵥ u := fun u hu => by
    have huW := (D0.isotropic_subspace_eq u).1 hu
    simp only [hA, Am_mulVec, prW_of_mem huW.1, huW.2, zero_smul, sub_zero, sub_self, zero_add, add_zero]
  have hAx : ∀ x ∈ Xsp k r, A *ᵥ x = x := fun x hx => Am_fix _ _ _ _ (prW_of_mid (X_mid hx))
  have hAnu : A *ᵥ D0.nu = ev k r z z' y := by
    simp only [hA, Am_mulVec, prW_of_mem D0.nu_mem, D0.nu_unit, one_smul, sub_self, mulVec_zero, zero_add]
  have hAiso : ∀ v w, herm (Hpk k r) (A *ᵥ v) (A *ᵥ w) = herm (Hpk k r) v w := by
    intro v w
    have hp := prW_mem hz v
    have hp' := prW_mem hz w
    have hv : herm (Hpk k r) v w = herm (Hpk k r) (v - prW k r z v) (w - prW k r z w) +
        herm (Hpk k r) (prW k r z v) (prW k r z w) := by
      conv_lhs => rw [← spa (prW k r z v) v, ← spa (prW k r z w) w]
      rw [hm_add_l, hm_add_r, hm_add_r, perp_l hp' v, perp_r hp w]
      ring
    set p := prW k r z v with hpdef
    set p' := prW k r z w with hp'def
    set α := herm (Hpk k r) p D0.nu with hα
    set β := herm (Hpk k r) p' D0.nu with hβ
    have hp0 : p - α • D0.nu ∈ D0.U0 :=
      (D0.isotropic_subspace_eq _).2 ⟨Wsp_sub hp (Wsp_smul _ D0.nu_mem), by rw [hm_sub_l, hm_smul_l, D0.nu_unit, mul_one, sub_self]⟩
    have hp0' : p' - β • D0.nu ∈ D0.U0 :=
      (D0.isotropic_subspace_eq _).2 ⟨Wsp_sub hp' (Wsp_smul _ D0.nu_mem), by rw [hm_sub_l, hm_smul_l, D0.nu_unit, mul_one, sub_self]⟩
    have h0 : herm (Hpk k r) (p - α • D0.nu) D0.nu = 0 := ((D0.isotropic_subspace_eq _).1 hp0).2
    have h0' : herm (Hpk k r) D0.nu (p' - β • D0.nu) = 0 := by
      rw [hm_symm _ hH_ct (p' - β • D0.nu) D0.nu, ((D0.isotropic_subspace_eq _).1 hp0').2, star_zero]
    have hpp : herm (Hpk k r) p p' = herm (Hpk k r) (p - α • D0.nu) (p' - β • D0.nu) + α * star β := by
      conv_lhs => rw [← spa (α • D0.nu) p, ← spa (β • D0.nu) p']
      rw [hm_add_l, hm_add_r, hm_add_r, hm_smul_r, hm_smul_l, hm_smul_l, hm_smul_r, h0, h0', D0.nu_unit]
      ring
    have f1 : herm (Hpk k r) (v - p) (Phi k r z z' y *ᵥ (p' - β • D0.nu)) = 0 := perp_l (hΦW _) v
    have f2 : herm (Hpk k r) (v - p) (ev k r z z' y) = 0 := perp_l heW v
    have f3 : herm (Hpk k r) (Phi k r z z' y *ᵥ (p - α • D0.nu)) (w - p') = 0 := perp_r (hΦW _) w
    have f4 := phi_iso hz D0 hy hd hom' hp0 hp0'
    have f5 : herm (Hpk k r) (Phi k r z z' y *ᵥ (p - α • D0.nu)) (ev k r z z' y) = 0 := hK5 _ hp0
    have f6 : herm (Hpk k r) (ev k r z z' y) (w - p') = 0 := perp_r heW w
    have f7 : herm (Hpk k r) (ev k r z z' y) (Phi k r z z' y *ᵥ (p' - β • D0.nu)) = 0 := by
      rw [hm_symm _ hH_ct _ (ev k r z z' y), hK5 _ hp0', star_zero]
    rw [hA, Am_mulVec, Am_mulVec, ← hpdef, ← hp'def, ← hα, ← hβ, hv, hpp]
    simp only [hm_add_l, hm_add_r, hm_smul_l, hm_smul_r, f1, f2, f3, f4, f5, f6, f7, he1]
    ring
  have hAU : A ∈ UWset k r z :=
    ⟨uh_of_herm _ hAiso, fun a => ⟨Am_fix _ _ _ _ (prW_of_mid (bvec_eI_mid a)),
      Am_fix _ _ _ _ (prW_of_mid (bvec_esI_mid a))⟩, Am_fix _ _ _ _ (prW_self hz)⟩
  have hinv : Hpk k r * Aᴴ * Hpk k r = A⁻¹ := (inv_uh hAU.1).symm
  rw [hinv]
  have haU : A⁻¹ ∈ UWset k r z := Wz.inv_mem A hAU
  have hleft : ∀ v, A⁻¹ *ᵥ (A *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hAU.1), one_mulVec]
  refine ⟨haU, uh_mul _ haU.1 hy, ?_, ?_, ?_, ?_⟩
  · have e := zhat_UW haU Wz'.one_mem y
    rw [mul_one] at e
    have : Gf k r z z' (A⁻¹ * y) = Gf k r z z' y := by unfold Gf Dmin; rw [e]
    rw [this]; exact hG
  · have e1 := omW_UW hz haU Wz'.one_mem y
    rw [mul_one] at e1
    have hsc : omW k r z z' y = ((Real.sqrt (herm (Hpk k r) (omW k r z z' y) (omW k r z z' y)).re : ℝ) : ℂ) •
        ev k r z z' y := by
      unfold ev nz
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', Complex.ofReal_one, one_smul]
    refine ⟨_, Real.sqrt_pos.2 hpos, ?_⟩
    rw [e1]
    conv_lhs => rw [hsc]
    rw [mulVec_smul, ← hAnu, hleft]
  · have e2 := omW'_UW hz hz' haU Wz'.one_mem y
    rw [mul_one, inv_one, one_mulVec] at e2
    exact ⟨t, ht, by rw [e2, hom']⟩
  · intro u hu
    have hx := sub_prW_X hz (lift_orth hd u)
    refine ⟨_, hx, _, lift_X D0 hy hom' hu, ?_⟩
    rw [aps, ← mulVec_mulVec]
    have e3 : y *ᵥ (Lm k r z z' y *ᵥ u) =
        A *ᵥ (u + (y *ᵥ (Lm k r z z' y *ᵥ u) - prW k r z (y *ᵥ (Lm k r z z' y *ᵥ u)))) := by
      rw [mulVec_add, hAu u hu, hAx _ hx, Phi_mulVec, aps]
    conv_lhs => rw [e3]
    rw [hleft]
end PI.UnitaryGroupMassFormula.GsFr
