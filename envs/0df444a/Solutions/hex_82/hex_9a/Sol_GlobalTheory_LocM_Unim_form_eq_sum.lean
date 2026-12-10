-- Prove2me | solution 1 for GlobalTheory.LocM.Unim.form_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:15:29.695489+00:00
-- url     : https://prove2.me/submissions/8b892356-c0c1-40fb-b474-0dcbe9ff135e

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SmoothOfRelativeDimensionTensor
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_d2.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullbackAndTensorModule
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_40.hex_53.Thm_GlobalTheory_AddLaw_Proportional_smul_left
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_03.hex_79.Thm_GlobalTheory_HermForm_smul_right
import Theorems.hex_9d.hex_f0.Thm_GlobalTheory_HermForm_sum_left
import Theorems.hex_d0.hex_58.Thm_GlobalTheory_HermForm_sum_right
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.LocM.Unim
variable (Λ : Unim E)
namespace GlobalTheory.LocM.Unim
theorem _root_.solution (x y : Fin Λ.n → E) : Λ.form x y = ∑ i, ∑ j, x i * Λ.gramE i j * star (y j) := by
  conv_lhs => rw [pi_eq_sum_univ' x, pi_eq_sum_univ' y, Λ.form.sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Λ.form.sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Λ.form.smul_left, Λ.form.smul_right, gramE]
  ring
end GlobalTheory.LocM.Unim
