-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_proof_0bde4f2e1fdc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:13:36.709373+00:00
-- url     : https://prove2.me/submissions/a92f0b5e-f9a3-4395-aa70-3eef043cf035

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Theorems.hex_79.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_sec_fa4c8ed30730
import Theorems.hex_c1.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_mixedDiff_const_c4b2aa26db96
import Theorems.hex_44.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_iterate_diffStep_33318e03f0cf
import Theorems.hex_e5.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_hilbPoly_eval_5bdcc33efd97
import Theorems.hex_1e.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_fwdDiff_hilbPoly_910526d6c41f
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_eventualValue_eq_46f00141f749
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_88.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_proof_77976d85e27e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open VeroneseGenDeg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace VeroneseGenDeg
theorem _root_.solution : VeroneseGenDeg.Statement := by
  intro D _
  set q := (coordIdeal ℤ (Veronese.x D)).map (MvPolynomial.map (Int.castRingHom ℚ)) with hq
  set g : ℤ → ℤ := fun j => GroundTheory.Heights₂.Heights.NumbersDVR.hilbFn (ι := GlobalTheory (Veronese.Idx D)) q (fun _ => j)
    with hgdef

  have hg : ∀ j : ℤ, 0 ≤ j → (g j : ℚ) = (hilbPoly D).eval (j : ℚ) := by
    intro j hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have h := SectionsRank.proof (Veronese.Fld D) (Veronese.Idx D) (Veronese.x D) n
    rw [finrank_sec] at h
    simp only [hgdef]
    rw [← hq] at h
    rw [h, Int.cast_natCast, Int.cast_natCast, hilbPoly_eval]
  have hev : ∀ᶠ m in atTop, GroundTheory.Heights₂.Heights.NumbersDVR.mixedDiff (fun _ : Fin D => (1 : Unit → ℤ))
      (GroundTheory.Heights₂.Heights.NumbersDVR.hilbFn (ι := GlobalTheory (Veronese.Idx D)) q) m = 2 ^ D := by
    filter_upwards [eventually_ge_atTop (fun _ : Unit => (D : ℤ))] with m hm
    have hm' : m = fun _ => m () := funext fun u => rfl
    have hD : (D : ℤ) ≤ m () := hm ()
    rw [mixedDiff_const, hm', iterate_diffStep]
    have key : (((fwdDiff (1 : ℤ))^[D] g (m () - D) : ℤ) : ℚ) = 2 ^ D := by
      rw [← fwdDiff_hilbPoly D ((m () - D : ℤ) : ℚ), fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [nsmul_eq_mul, mul_one, smul_eq_mul, zsmul_eq_mul]
      push_cast
      rw [hg _ (by omega)]
      push_cast
      ring
    exact_mod_cast key
  unfold genDeg GroundTheory.Heights₂.Heights.NumbersDVR.intNum
  apply eventualValue_eq
  convert hev
end VeroneseGenDeg
end GroundTheory.Heights₂.Heights.HilbertSamuel
