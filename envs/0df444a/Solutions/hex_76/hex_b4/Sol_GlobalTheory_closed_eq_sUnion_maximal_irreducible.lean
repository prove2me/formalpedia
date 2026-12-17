-- Prove2me | solution 1 for GlobalTheory.closed_eq_sUnion_maximal_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:22.817286+00:00
-- url     : https://prove2.me/submissions/ce4c927e-59c8-4501-8721-84312eeb4186

import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleComponentsNoetherianFinite
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
open GlobalTheory.HorComp
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Type) [TopologicalSpace X] [NoetherianSpace X] (S : Set X), IsClosed S → {W : Set X | Maximal (fun W : Set X => _root_.IsIrreducible W ∧ W ⊆ S) W}.Finite ∧ ⋃₀ {W : Set X | Maximal (fun W : Set X => _root_.IsIrreducible W ∧ W ⊆ S) W} = S ∧ ∀ W : Set X, Maximal (fun W : Set X => _root_.IsIrreducible W ∧ W ⊆ S) W → IsClosed W := by
  intro X _ _ S hS
  obtain ⟨F, hF, hc, hi, hU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  have key : ∀ W : Set X, _root_.IsIrreducible W → W ⊆ S → ∃ t ∈ F, W ⊆ t := by
    intro W hW hWS
    obtain ⟨t, ht, hWt⟩ := isIrreducible_iff_sUnion_isClosed.1 hW hF.toFinset
      (fun z hz => hc z (hF.mem_toFinset.1 hz)) (by rw [hF.coe_toFinset, ← hU]; exact hWS)
    exact ⟨t, hF.mem_toFinset.1 ht, hWt⟩
  have hsub : ∀ t ∈ F, t ⊆ S := fun t ht => by
    rw [hU]; exact Set.subset_sUnion_of_mem ht
  refine ⟨hF.subset ?_, ?_, ?_⟩
  · intro W hW
    rw [Set.mem_setOf_eq] at hW
    obtain ⟨t, ht, hWt⟩ := key W hW.prop.1 hW.prop.2
    have h : t ⊆ W := hW.le_of_ge ⟨hi t ht, hsub t ht⟩ hWt
    have : W = t := Set.Subset.antisymm hWt h
    rw [this]; exact ht
  · apply Set.Subset.antisymm
    · exact Set.sUnion_subset fun W hW => hW.1.2
    · intro x hx
      have hx' : x ∈ ⋃₀ F := hU ▸ hx
      obtain ⟨t, ht, hxt⟩ := hx'
      obtain ⟨m, htm, hm⟩ := hF.exists_le_maximal ht
      refine ⟨m, ⟨⟨hi m hm.prop, hsub m hm.prop⟩, ?_⟩, htm hxt⟩
      intro W hW hmW
      obtain ⟨t', ht', hWt'⟩ := key W hW.1 hW.2
      exact le_trans hWt' (hm.le_of_ge ht' (le_trans hmW hWt'))
  · intro W hW
    have h : closure W ⊆ W := hW.le_of_ge
      ⟨hW.prop.1.closure, closure_minimal hW.prop.2 hS⟩ subset_closure
    exact closure_subset_iff_isClosed.1 h
end GlobalTheory
