-- Prove2me | solution 1 for GlobalTheory.FlagAmple.PlkVal.unitAt_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:32.340209+00:00
-- url     : https://prove2.me/submissions/a37ac028-33f8-4963-b94f-3bcc7ab645c7

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGeneration
import Theorems.hex_b4.hex_a5.Thm_GlobalTheory_FlagAmple_PlkVal_isEqn_detDiv
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkVal
open GlobalTheory.FlagAmple.PlkLoc GlobalTheory.ProjSpace GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.FlagBundle GlobalTheory.FlagEmb GlobalTheory.QCoh.Qcqs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}
namespace GlobalTheory.FlagAmple.PlkVal
theorem _root_.solution (C : FlagCpt Z e) (y : C.Y.X) (τ : E →+* ℂ) (u : Fin (Dw.mult τ) → C.Y.Fnˣ)
    (hu : ∀ a, (C.gr τ a).IsEqn y (u a)) (i : ℕ) (hi : i ≤ Dw.mult τ) (j : (toLB (-detDiv C τ i)).ι)
    (hj : y ∈ (toLB (-detDiv C τ i)).U j) :
    UnitAt y ((∏ a : Fin i, (u (Fin.castLE hi a) : C.Y.Fn)) * j.1.2) := by
  have h2 := (isEqn_detDiv C y τ u hu i hi).neg.iff_unitAt.1 (j.2.2 y hj)
  rw [Units.val_inv_eq_inv_val, div_inv_eq_mul, Units.coe_prod, mul_comm] at h2
  exact h2
end GlobalTheory.FlagAmple.PlkVal
