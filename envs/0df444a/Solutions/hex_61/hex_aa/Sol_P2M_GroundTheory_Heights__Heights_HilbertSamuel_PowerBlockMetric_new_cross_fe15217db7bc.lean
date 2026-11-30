-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_new_cross_fe15217db7bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:22.774563+00:00
-- url     : https://prove2.me/submissions/7e605a26-2ad5-44c8-abd3-9dc0be8906e0

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Theorems.hex_3e.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_homog_aecbc84f8639
import Theorems.hex_21.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_rename_d7c93479b684
import Theorems.hex_92.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_mConeMap_new_28372a232862
import Theorems.hex_67.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_eval_rename_old_a9cec49d124d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n N : ℕ} {v : Fin N → Ω} {j j' : Fin N}
    {g h g' h' : MRing ι} (hr : IsRep y a n (v j) g h) (hr' : IsRep y a n (v j') g' h')
    {z : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v))) :
    z ⟨none, j⟩ * (eval (basePart₂ z) (map (Int.castRingHom ℂ) g') *
        eval (basePart₂ z) (map (Int.castRingHom ℂ) h)) =
      z ⟨none, j'⟩ * (eval (basePart₂ z) (map (Int.castRingHom ℂ) g) *
        eval (basePart₂ z) (map (Int.castRingHom ℂ) h')) := by
  obtain ⟨dg, dh, hg, hh, hd, hy⟩ := hr
  obtain ⟨dg', dh', hg', hh', hd', hy'⟩ := hr'
  have hdeg : dg' + dh = dg + dh' := by
    funext k
    simp only [Pi.add_apply]
    zify
    linear_combination hd' k - hd k
  have e1 := mConeMap_homog y (homog_mul hg' hh)
  have e2 := mConeMap_homog y (homog_mul hg hh')
  rw [hdeg] at e1
  have a1 : aeval y (g' * h) = v j' * aeval y h' * aeval y h := by rw [map_mul, hy']
  have a2 : aeval y (g * h') = v j * aeval y h * aeval y h' := by rw [map_mul, hy]
  have hmem : (X ⟨none, j⟩ * rename (oldIdx N) (g' * h) - X ⟨none, j'⟩ * rename (oldIdx N) (g * h') :
      MRing (addIdx ι N)) ∈ mCoordIdeal (addBlock y v) := by
    show _ ∈ RingHom.ker (mConeMap (addBlock y v))
    rw [RingHom.mem_ker, map_sub, map_mul (mConeMap (addBlock y v)), map_mul (mConeMap (addBlock y v)),
      mConeMap_rename, mConeMap_rename, e1, e2, a1, a2, mConeMap_new, mConeMap_new]
    simp only [map_mul, rename_C]
    ring
  have := hz.2 _ hmem
  simp only [map_sub, map_mul, map_X, eval_X, eval_rename_old, sub_eq_zero] at this
  simpa only [map_mul, eval_mul] using this
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
