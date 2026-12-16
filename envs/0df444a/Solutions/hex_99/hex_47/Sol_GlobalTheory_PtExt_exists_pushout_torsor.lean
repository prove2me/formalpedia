-- Prove2me | solution 1 for GlobalTheory.PtExt.exists_pushout_torsor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:54.573973+00:00
-- url     : https://prove2.me/submissions/68b3fffa-847d-4c6b-91a5-f0839d13d124

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_ea.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorSectionEveryPointStatement
import Definitions.hex_5a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionDifferenceOneCochainStatement
import Definitions.hex_f1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAdditionTwoPointFunctionStatement
import Definitions.hex_e5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocOfIsSecDiff
import Definitions.hex_7d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAddOfIsSecDiffIsSecAdd
import Definitions.hex_82.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiEqOfTorsion
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutTorsorNTorsionCharacter
import Theorems.hex_47.hex_0f.Thm_GlobalTheory_PtExt_chi_eq_of_torsion
import Theorems.hex_5f.hex_be.Thm_GlobalTheory_PtExt_isAdd_of_isSecDiff_isSecAdd
import Theorems.hex_75.hex_23.Thm_GlobalTheory_PtExt_isCoc_of_isSecDiff
import Theorems.hex_e4.hex_1a.Thm_GlobalTheory_T_exists_pushoutTorsorSection_every_point
import Theorems.hex_b3.hex_41.Thm_GlobalTheory_T_exists_sectionAddition_two_point_function
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_T_exists_sectionDifference_one_cochain
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.PtExt
namespace GlobalTheory.PtExt
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (n : ℕ), (n : R) = 0 → HasRoots A n → ∀ b : Fn0 A, IsTorsChar n b → ∃ (u : Fn1 A) (g : Fn2 A), IsCoc (whole A) u ∧ IsAdd u g ∧ ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), x ^ n = 1 → chi n g D x = b D x := by
  intro R _ A _ _ n hn hR b hb
  let S : SecFam A := fun D _ _ x ↦ Classical.choose (GlobalTheory.T.exists_pushoutTorsorSection_every_point R A n hR b hb D x)
  have hS : ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), IsSec n b x (S D x) :=
    fun D _ _ x ↦ Classical.choose_spec (GlobalTheory.T.exists_pushoutTorsorSection_every_point R A n hR b hb D x)
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_sectionDifference_one_cochain R A n hR b hb S hS
  obtain ⟨g, hg⟩ := GlobalTheory.T.exists_sectionAddition_two_point_function R A n hR b hb S hS
  exact ⟨u, g, isCoc_of_isSecDiff R A n hR b hb S hS u hu,
    isAdd_of_isSecDiff_isSecAdd R A n hR b hb S hS u g hu hg,
    chi_eq_of_torsion R A n hn hR b hb S hS g hg⟩
end GlobalTheory.PtExt
