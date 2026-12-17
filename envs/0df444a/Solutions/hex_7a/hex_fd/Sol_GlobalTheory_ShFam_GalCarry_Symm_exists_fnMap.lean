-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Symm.exists_fnMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:53.486161+00:00
-- url     : https://prove2.me/submissions/150e1d44-4d35-4942-bdcf-ae63ed7741d9

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_1d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIsoSymm
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp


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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Symm
variable {F : Type} [Field F] {Y Y' : Var F}
namespace GlobalTheory.ShFam.GalCarry.Symm
theorem _root_.solution (f : Y.X ⟶ Y'.X) [IsOpenImmersion f] :
    ∃ ψ : Y'.Fn →+* Y.Fn, genericPt Y ≫ f = spMap ψ ≫ genericPt Y' := by
  have h : f (genericPoint Y.X) ⤳ genericPoint Y'.X := by
    rw [genericPoint_eq_of_isOpenImmersion f]
  refine ⟨(Y'.X.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint Y.X)).hom, ?_⟩
  change Y.X.fromSpecStalk _ ≫ f =
    Spec.map (Y'.X.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint Y.X)) ≫ Y'.X.fromSpecStalk _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]
end GlobalTheory.ShFam.GalCarry.Symm
