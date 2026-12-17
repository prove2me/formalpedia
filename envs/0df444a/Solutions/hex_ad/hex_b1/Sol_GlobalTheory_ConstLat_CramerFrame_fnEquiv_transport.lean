-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.fnEquiv_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:33:58.291891+00:00
-- url     : https://prove2.me/submissions/fea40fd5-96f5-4fb4-967d-50409f898cad

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_Cartier_unitAt_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_7a.hex_47.Thm_GlobalTheory_ConstLat_CramerFrame_fnEquiv_apply
import Theorems.hex_7e.hex_8b.Thm_GlobalTheory_ConstLat_RelFlag_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_5c.hex_3a.Thm_GlobalTheory_HtGen_SplitCover_isPreimmersion_j
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_fnMap_iff
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame
namespace GlobalTheory.ConstLat.CramerFrame
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y), (∀ (z : V.G) (f : V.X.functionField), (RegAt z (fnEquiv V f) ↔ RegAt (V.j z) f) ∧ (UnitAt z (fnEquiv V f) ↔ UnitAt (V.j z) f)) ∧ ∀ {K : Type} [Field K] (z : Sp K ⟶ V.G) (f : V.X.functionField), RegAt (V.j (below z)) f → valAt z (fnEquiv V f) = valAt (z ≫ V.j) f := by
  intro F _ _ Y V
  have := GlobalTheory.HtGen.SplitCover.isPreimmersion_j V
  have hreg : ∀ (z : V.G) (f : V.X.functionField), RegAt z (fnEquiv V f) ↔ RegAt (V.j z) f := by
    intro z f
    rw [fnEquiv_apply]
    exact GlobalTheory.TrueGeo.SmallSec.regAt_fnMap_iff _ _
  refine ⟨fun z f => ⟨hreg z f, ?_⟩, ?_⟩
  · by_cases hf : f = 0
    · subst hf
      rw [map_zero]
      exact ⟨fun h => absurd rfl h.ne_zero, fun h => absurd rfl h.ne_zero⟩
    · have hf' : fnEquiv V f ≠ 0 := (map_ne_zero _).2 hf
      rw [unitAt_iff hf, unitAt_iff hf', ← map_inv₀, hreg, hreg]
  · intro K _ z f h
    rw [fnEquiv_apply]
    exact GlobalTheory.TrueGeo.SmallSec.valAt_fnMap _ _ z h
end GlobalTheory.ConstLat.CramerFrame
