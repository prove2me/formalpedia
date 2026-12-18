-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.latticeAt_omega_eq_inf_hodgeTateSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:04.524188+00:00
-- url     : https://prove2.me/submissions/48525681-24f5-499b-8c0f-a5fbec8acc42

import Mathlib
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Definitions.hex_1c.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtOmPHtEval
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField
open scoped TensorProduct NNReal CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM
open HTm
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.HTm
variable (ct : At S κ p)
namespace GlobalTheory.LocM.HTm
theorem _root_.solution {n : ℕ} (h : HTOn (ct.Xn n) n) (y : ct.Pt (ct.Xn n)) :
    latAt ct y (omP h) = (htpTrue ct).om y ⊓ (Ospan (C := (ct.fld y).C) (Set.range (htEval ct h y)) ⊔
      ((htpTrue ct).om y).map (DistribSMul.toAddMonoidHom ((htpTrue ct).OmV y) ((p : (ct.fld y).C) ^ n))) :=
  latAt_omP ct h y (pow_dvd_A ct n) (isValAt_htEval ct h y)
end GlobalTheory.LocM.HTm
