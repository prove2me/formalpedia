-- Prove2me | solution 1 for GlobalTheory.LabelTorsion.pt_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:21:02.716284+00:00
-- url     : https://prove2.me/submissions/0131c1fb-140e-41ed-98f5-475d9b20ce32

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_85.hex_98.Thm_GlobalTheory_ZH_LabelKernel_pt_pow_eq_one
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LabelTorsion

theorem solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) (b : S.Gam) :
    ρ.pt b ^ (S.r * S.N) = 1 := by
  exact GlobalTheory.ZH.LabelKernel.pt_pow_eq_one ρ b
