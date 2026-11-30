-- Prove2me | solution 1 for SNumbers.isSNumberSequence_bernsteinNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T04:00:38.887404+00:00
-- url     : https://prove2.me/submissions/c391ec28-768a-466a-a9fa-71384a29bad3

module
public import Definitions.hex_69.hex_54.Def_SNumbers_ContinuousLinearMapRank
public import Definitions.hex_2f.hex_e2.Def_SNumbers_Injectivity
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Theorems.hex_af.hex_28.Thm_SNumbers_bernsteinNumber_nonneg
public import Theorems.hex_ea.hex_47.Thm_SNumbers_bernsteinNumber_zero_eq_norm
public import Theorems.hex_33.hex_df.Thm_SNumbers_bernsteinNumber_antitone
public import Theorems.hex_20.hex_ac.Thm_SNumbers_bernsteinNumber_add_le
public import Theorems.hex_82.hex_f3.Thm_SNumbers_bernsteinNumber_eq_zero_of_rank_le
public import Theorems.hex_9c.hex_c4.Thm_SNumbers_bernsteinNumber_id_euclidean
public import Theorems.hex_1f.hex_c9.Thm_SNumbers_bernsteinNumber_comp_comp_le
public import Theorems.hex_4a.hex_6f.Thm_ContinuousLinearMap_rank_zero
public import Theorems.hex_8a.hex_99.Thm_SNumbers_Additive_subadditive
public import Theorems.hex_0d.hex_3b.Thm_Submodule_liftQL_mkQL
attribute [local simp] ContinuousLinearMap.rank_zero
attribute [local simp] Submodule.liftQL_mkQL


attribute [local simp] SNumbers.bernsteinNumber_zero_eq_norm

set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
namespace SNumbers
theorem _root_.solution :
    IsSNumberSequence (𝕜 := 𝕜)
        (fun {_X _Y} _ _ _ _ S n => bernsteinNumber S n) where
  nonneg := fun S n => bernsteinNumber_nonneg S n
  norm_at_zero := fun S => bernsteinNumber_zero_eq_norm S
  antitone := fun S n => bernsteinNumber_antitone S n
  subadditive := fun S T n => bernsteinNumber_add_le S T n
  ideal := fun A S B n => bernsteinNumber_comp_comp_le A S B n
  vanishes_on_low_rank := fun _ _ h => bernsteinNumber_eq_zero_of_rank_le h
  normalised_at_id := fun n => bernsteinNumber_id_euclidean n
end SNumbers
