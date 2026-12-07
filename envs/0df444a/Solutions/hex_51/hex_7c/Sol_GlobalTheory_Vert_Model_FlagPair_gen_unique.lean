-- Prove2me | solution 1 for GlobalTheory.Vert.Model.FlagPair.gen_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:51.520769+00:00
-- url     : https://prove2.me/submissions/fe81fc87-cb59-438b-a9f4-7f2381495d67

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
variable {Z : Model O} {E E' : Z.X.Modules} {N : ℕ}
open GlobalTheory.Vert.Model.FlagPair
variable {φ : Z.GenIso E E'} (P : FlagPair φ N)
namespace GlobalTheory.Vert.Model.FlagPair
theorem _root_.solution (i : Fin (N + 1)) (ψ : Z.GenIso (P.fl.F i) (P.fl'.F i))
    (h : ψ.hom ≫ Z.genRes.map (P.fl'.ι i) = Z.genRes.map (P.fl.ι i) ≫ φ.hom) : ψ = P.gen i :=
  Iso.ext ((cancel_mono _).1 (h.trans (P.gen_ι i).symm))
end GlobalTheory.Vert.Model.FlagPair
