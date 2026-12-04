-- Prove2me | solution 1 for GlobalTheory.FlagPush.Meet.val_spMap_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:09.522587+00:00
-- url     : https://prove2.me/submissions/ed7c8686-55a1-410c-8daf-b10ce14b59cf

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Definitions.hex_1a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixElementaryShearPropertiesStatement
import Definitions.hex_f0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearedGenericFlagEqGenericFlagAtSpecial
import Theorems.hex_3d.hex_8a.Thm_GlobalTheory_Adelic_LinSys_val_spMap_comp
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_33.hex_36.Thm_GlobalTheory_ZH_RatModel_O_genericPoint
import Theorems.hex_4b.hex_34.Thm_GlobalTheory_ZH_RatModel_val_pt
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_ZH_RatModel_val_spMap_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.Meet
namespace GlobalTheory.FlagPush.Meet
theorem _root_.solution {F : Type} [Field F] (Y : Var F) {K : Type} [Field K] (σ : Y.Fn →+* K) (x : Y.Fn) :
    (ratOf Y).val (spMap σ ≫ (ratOf Y).pt) x = σ x := by
  have hx : x ∈ (ratOf Y).O ((ratOf Y).pt (IsLocalRing.closedPoint Y.Fn)) := by
    refine (congrArg (fun z => x ∈ (ratOf Y).O z) ((ratOf Y).pt_apply _)).mpr ?_
    rw [RatModel.O_genericPoint]; exact Algebra.mem_top
  have h := RatModel.val_spMap_comp (M := ratOf Y) σ (ratOf Y).pt specializes_rfl ⟨x, hx⟩
  rw [RatModel.valLoc_eq_val] at h
  exact h.trans (congrArg σ (RatModel.val_pt x))
end GlobalTheory.FlagPush.Meet
