-- Prove2me | solution 1 for GlobalTheory.ComplexUniformization.complex_unif_of_sig_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:00:24.059798+00:00
-- url     : https://prove2.me/submissions/06c7440d-6068-441e-b88d-7eaadf5f397f

import Mathlib
import Definitions.hex_56.hex_f1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointsNonemptyUnitaryGaussian
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ComplexUniformization
namespace GlobalTheory.ComplexUniformization
theorem _root_.solution (h : ComplexUniformizationSigOne) : GlobalTheory.LKCx.CxUnif := by
  intro p _ D G L hD R _ b σ ρ hm ht N hN hNp M v hv
  refine h p D G L hD.1 (Or.inr ⟨hD.2.2, ?_⟩) R b σ ρ hm ht N hN hNp M v hv
  have h1 := hD.2.1
  have h2 := D.n_pos
  omega
end GlobalTheory.ComplexUniformization
