-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_cross_mem_48998bffae96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:56.386531+00:00
-- url     : https://prove2.me/submissions/19aba04e-2705-44a6-af78-fde7030d55d5

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
import Theorems.hex_cb.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_mem_iff_b5eda2e1cf5a
import Theorems.hex_9b.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_none_95dd01481a4d
import Theorems.hex_4e.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_extend_some_some_314bc9f089bd
import Theorems.hex_b7.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_aeval_rename_old_a1163f474e42
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sub_b34a72b8a17a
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
theorem _root_.solution {N : ℕ} {y : (Σ k, ι k) → Ω} {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {m : ℕ} {v : Fin N → Ω} {i i' : Fin N}
    {G H G' H' : MRing ι} (r : IsRep y A.a m (v i) G H) (r' : IsRep y A.a m (v i') G' H') :
    (X ⟨none, i⟩ : MRing (addIdx ι N)) * rename (oldV N) H * rename (oldV N) G' -
      X ⟨none, i'⟩ * rename (oldV N) H' * rename (oldV N) G ∈ mCoordIdeal (addBlock y v) := by
  obtain ⟨dg, dh, hg, hh, hd, hy⟩ := r
  obtain ⟨dg', dh', hg', hh', hd', hy'⟩ := r'
  have hb := isBlockMap_oldV (ι := ι) N
  refine (mem_iff _ (homog_sub (homog_mul (homog_mul (homog_X _) (Inter.rename_isMultiHomog hb hh))
    (Inter.rename_isMultiHomog hb hg')) (homog_congr (homog_mul (homog_mul (homog_X _)
      (Inter.rename_isMultiHomog hb hh')) (Inter.rename_isMultiHomog hb hg)) fun k => ?_))).mpr ?_
  · cases k with
    | none => simp only [Pi.add_apply, extend_some_none]
    | some k =>
      simp only [Pi.add_apply, extend_some_some]
      have e1 := hd k
      have e2 := hd' k
      zify
      linarith
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, aeval_X, aeval_X, aeval_rename_old, aeval_rename_old,
      aeval_rename_old, aeval_rename_old, hy, hy']
    show v i * _ * (v i' * _) - v i' * _ * (v i * _) = 0
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
