-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.scalar_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:45.634106+00:00
-- url     : https://prove2.me/submissions/6561cdda-911c-4abe-8272-bd2686ab536e

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarMulSelfOfPair
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatCopyIff
import Definitions.hex_48.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtremalVectorMemLowestKType
import Theorems.hex_d9.hex_90.Thm_GlobalTheory_TwInputs_Move_isNorm_move_iff
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_65.hex_72.Thm_GlobalTheory_TwInputs_Move_RatUp_rat_copy_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}
namespace GlobalTheory.TwInputs.Move
theorem _root_.solution : ∀ {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyTw D D' ι e) {X : RealSide D} {X' : RealSide D'} (m : RealMove X X' ι) {S : NX.RatDat D.ntw} {YS : NX.NExpRealS X.R X.cG S} {S' : NX.RatDat D'.ntw}
    {YS' : NX.NExpRealS X'.R X'.cG S'} {ρ : Setup D.ntw} {ρ' : Setup D'.ntw}, SameSetup ρ ρ' → ∀ (hρ : ρ.Good) (hρ' : ρ'.Good),
    RealPin X.R X.cG ρ → RealPin X'.R X'.cG ρ' →
    (∀ j, FWT.IsChosenExtremalVector X.R.toRealDat j (sg0 D X.A3.A) (X.geo.v₀ j _)) →
    (∀ j, FWT.IsChosenExtremalVector X'.R.toRealDat j (sg0 D' X'.A3.A) (X'.geo.v₀ j _)) →
    (∀ c : ℂ, RdRel h (fun i j b => realRd YS X.geo.v₀ hρ i j b c) (fun i j b => realRd YS' X'.geo.v₀ hρ' i j b c)) →
    ∀ (i : D.ntw.Tw) (i' : D'.ntw.Tw), HEq i i' → ∀ (j : Fin D.R.m) b (ν : ℂ),
      IsScalar YS X.geo.v₀ hρ i j b ν → IsScalar YS' X'.geo.v₀ hρ' i' (h.cm j) b ν := by
  intro D D' ι e h X X' m S YS S' YS' ρ ρ' hs hρ hρ' _ _ hv hv' hrd i i' hi j b ν hS
  have hN := fun ν => isNorm_move_iff h m hs hv hv' i i' hi j b ν
  have hR := fun c => RatUp.rat_copy_iff h hs hρ hρ' _ _ (hrd c) i i' hi j b
  exact ⟨hS.ne, fun ⟨ν', h'⟩ => (hN ν).1 (hS.norm ⟨ν', (hN ν').2 h'⟩),
    fun ⟨ν', hn', hr'⟩ => (hR ν).1 (hS.rat ⟨ν', (hN ν').2 hn', (hR ν').2 hr'⟩)⟩
end GlobalTheory.TwInputs.Move
