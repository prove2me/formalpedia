-- Prove2me | solution 1 for GlobalTheory.OneBasis.UnitTerm.exists_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:06:58.892272+00:00
-- url     : https://prove2.me/submissions/1d41ca89-e7dd-4b92-bfd6-68f8118762bf

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsionLift
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_c1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointPrimitiveComponentValuationZer
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnitTerm
open TWM TWO
namespace GlobalTheory.OneBasis.UnitTerm
theorem _root_.solution {n : ℕ} (c : Fin n → WithTop ℚ) (h₀ : ∀ i, 0 ≤ c i)
    (h : ∀ q : ℚ, 0 < q → ¬ ∀ i, (q : WithTop ℚ) ≤ c i) : ∃ i, c i = 0 := by
  by_contra hc
  have h₁ : (0 : WithTop ℚ) < Finset.univ.inf c := (Finset.lt_inf_iff (WithTop.coe_lt_top 0)).2 fun i _ =>
    lt_of_le_of_ne (h₀ i) fun e => hc ⟨i, e.symm⟩
  obtain ⟨q, hq, hq'⟩ := WithTop.lt_iff_exists_coe_btwn.1 h₁
  exact h q (WithTop.coe_lt_coe.1 hq) fun i => hq'.le.trans (Finset.inf_le (Finset.mem_univ i))
end GlobalTheory.OneBasis.UnitTerm
