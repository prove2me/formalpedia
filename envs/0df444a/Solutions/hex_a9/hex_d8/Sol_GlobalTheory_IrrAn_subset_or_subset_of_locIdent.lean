-- Prove2me | solution 1 for GlobalTheory.IrrAn.subset_or_subset_of_locIdent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:24.315667+00:00
-- url     : https://prove2.me/submissions/07776150-0914-4b9e-b82e-4849718f1ca2

import Definitions.hex_91.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnOfHoloOn
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserFiniteGenerationVector
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_IrrAn_isClosed_of_isAnalyticSubset
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
open GlobalTheory.IrrAn
open GlobalTheory GlobalTheory.IrrAn
open ReciprocityTheory.AnForm.M
namespace GlobalTheory.IrrAn
theorem _root_.solution : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y] (A : FinHolAtlas d Y) (S Z₁ Z₂ : Set Y), IsPreconnected S → S.Nonempty → GlobalTheory.IrrAn.LocIdent A S → A.IsAnalyticSubset Z₁ → A.IsAnalyticSubset Z₂ → S ⊆ Z₁ ∪ Z₂ → S ⊆ Z₁ ∨ S ⊆ Z₂ := by
  intro d Y _ A S Z₁ Z₂ hS _ hL hA1 hA2 hsub
  by_cases h1 : S ⊆ Z₁
  · exact Or.inl h1
  right
  obtain ⟨x0, hx0S, hx0Z⟩ := Set.not_subset.1 h1
  have hZ1c : IsClosed Z₁ := GlobalTheory.IrrAn.isClosed_of_isAnalyticSubset A hA1
  let G : Set Y := {x | ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Z₂}
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.Eventually.eventually_nhds hx
  have hGcl : ∀ x ∈ S, x ∈ closure (S ∩ G) → x ∈ G := by
    intro x hxS hx
    obtain ⟨W, hW, hxW, r, f, hf, hZW⟩ := hA2 x
    obtain ⟨N, hN, hxN, hNW, hNid⟩ := hL x hxS W hW hxW
    obtain ⟨x', hx'N, hx'S, hx'G⟩ := mem_closure_iff.1 hx N hN hxN
    have hvan : ∀ i, ∀ y ∈ S ∩ N, f i y = 0 := by
      intro i
      refine hNid (f i) (hf i) x' ⟨hx'S, hx'N⟩ ?_
      filter_upwards [hx'G, hN.mem_nhds hx'N] with y hy hyN hyS
      have hyZW : y ∈ Z₂ ∩ W := ⟨hy hyS, hNW hyN⟩
      rw [hZW] at hyZW
      exact hyZW.2 i
    show ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Z₂
    filter_upwards [hN.mem_nhds hxN] with y hyN hyS
    have hy : y ∈ {y ∈ W | ∀ i, f i y = 0} := ⟨hNW hyN, fun i => hvan i y ⟨hyS, hyN⟩⟩
    rw [← hZW] at hy
    exact hy.1
  have hx0G : x0 ∈ G := by
    show ∀ᶠ y in 𝓝 x0, y ∈ S → y ∈ Z₂
    filter_upwards [hZ1c.isOpen_compl.mem_nhds hx0Z] with y hy hyS
    exact (hsub hyS).resolve_left hy
  have hSG : S ⊆ G := by
    haveI := Subtype.preconnectedSpace hS
    let T : Set S := Subtype.val ⁻¹' G
    have hTc : IsClopen T := by
      refine ⟨?_, hGo.preimage continuous_subtype_val⟩
      refine isClosed_of_closure_subset fun x hx => ?_
      rw [closure_subtype] at hx
      apply hGcl x x.2
      refine closure_mono ?_ hx
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    rcases isClopen_iff.1 hTc with h | h
    · have hm : (⟨x0, hx0S⟩ : S) ∈ T := hx0G
      rw [h] at hm
      exact absurd hm (Set.notMem_empty _)
    · intro x hx
      have hm : (⟨x, hx⟩ : S) ∈ T := by rw [h]; trivial
      exact hm
  intro x hx
  exact Filter.Eventually.self_of_nhds (hSG hx) hx
end GlobalTheory.IrrAn
