-- Prove2me | solution 1 for GlobalTheory.VdmCoef.bc_vdm_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:38:58.581714+00:00
-- url     : https://prove2.me/submissions/2ced49c0-1fbf-412a-8855-e883e2f4fa2a

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Theorems.hex_ba.hex_a6.Thm_GlobalTheory_VdmCoef_total_eq
import Theorems.hex_10.hex_a7.Thm_GlobalTheory_VdmCoef_coef_block
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.VdmCoef
variable {ι : Type} [Fintype ι] {r : ι → ℕ}
variable {I : Type} [Fintype I] {c : I → ℝ} {n : I → (Σ a, Fin (r a)) → ℝ}
namespace GlobalTheory.VdmCoef
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (a : ι), ∃ κ : ℝ, ∀ (I : Type) [Fintype I] (c : I → ℝ) (n : I → (Σ a, Fin (r a)) → ℤ), ∑ j, c j • lin (fun x => (n j x : ℝ)) ^ Fintype.card (Σ a, Low (r a)) = vdm r → ∀ θ : (Σ a, Fin (r a)) → ℝ, ∑ j, c j * ((Fintype.card (Σ a, Low (r a))).factorial * ∑ s : Option (Σ a, Low (r a)), bcDiag a s * ∏ s' ∈ Finset.univ.erase s, ∑ x, (n j x : ℝ) * rootDiag θ x s') = κ * ∑ i : Fin (r a), ((r a : ℝ) - 1 - 2 * (i : ℕ)) * θ ⟨a, i⟩ := by
  intro ι _ r a
  by_cases H : ∃ (J : Type) (_ : Fintype J) (c' : J → ℝ) (n' : J → (Σ a, Fin (r a)) → ℝ),
      ∑ j, c' j • lin (n' j) ^ Fintype.card (Σ a, Low (r a)) = vdm r
  · obtain ⟨J, _, c', n', h'⟩ := H
    refine ⟨-((Fintype.card (Σ a, Low (r a))).factorial * (∑ j, c' j * ∏ t, root (n' j) t) / 2),
      fun I _ c n h θ => ?_⟩
    rw [← total_eq h h']
    exact coef_block a h θ
  · exact ⟨0, fun I _ c n h => (H ⟨I, _, c, _, h⟩).elim⟩
end GlobalTheory.VdmCoef
