-- Prove2me | solution 1 for GlobalTheory.SNCRankDrop.analyticAt_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:04:30.529485+00:00
-- url     : https://prove2.me/submissions/591bf2b5-615e-4e75-8d4d-8935dc716e87

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCRankDrop
open Filter Topology
namespace GlobalTheory.SNCRankDrop
theorem _root_.solution {a b : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FinHolAtlas a X} {B : FinHolAtlas b Y} {μ : Y → X} (hμ : HoloMap B A μ)
    {χ : OpenPartialHomeomorph Y (Fin b → ℂ)} (hχ : IsCompatChart B χ) (k : Fin A.n)
    {z : Fin b → ℂ} (hz : z ∈ χ.target) (hk : μ (χ.symm z) ∈ (A.chart k).source) :
    AnalyticAt ℂ (fun z => A.chart k (μ (χ.symm z))) z := by
  obtain ⟨j₀, hj₀⟩ := B.cover (χ.symm z)
  have h1 : AnalyticAt ℂ (B.chart j₀ ∘ χ.symm) z := (hχ j₀).2 z ⟨hz, hj₀⟩
  have h2 : AnalyticAt ℂ (A.chart k ∘ μ ∘ (B.chart j₀).symm) ((B.chart j₀ ∘ χ.symm) z) := by
    refine hμ.2 j₀ k _ ⟨(B.chart j₀).map_source hj₀, ?_⟩
    simp only [Function.comp_apply, Set.mem_preimage, (B.chart j₀).left_inv hj₀]
    exact hk
  refine (h2.comp h1).congr ?_
  filter_upwards [(χ.isOpen_inter_preimage_symm (B.chart j₀).open_source).mem_nhds ⟨hz, hj₀⟩]
    with y hy
  simp only [Function.comp_apply, (B.chart j₀).left_inv hy.2]
end GlobalTheory.SNCRankDrop
