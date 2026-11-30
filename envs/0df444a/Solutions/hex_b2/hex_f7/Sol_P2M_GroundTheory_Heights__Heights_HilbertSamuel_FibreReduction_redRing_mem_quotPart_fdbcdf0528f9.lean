-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redRing_mem_quotPart_fdbcdf0528f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:16:23.308243+00:00
-- url     : https://prove2.me/submissions/2aff352b-686d-4b41-a5a9-29a74da2d514

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_e9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
import Theorems.hex_e8.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution (c : K → ℤ) {m : MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ}
    (hm : m ∈ KH.quotPart ℤ (GenOnFibres.idealOver y ℤ) c) :
    redRing y p m ∈ KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p)) c := by
  refine span_int_induction _ (P := fun m => redRing y p m ∈ KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p)) c)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨F, ⟨hc, hF⟩, rfl⟩
    rw [redRing_mk]
    exact Submodule.subset_span ⟨_, ⟨hc, GenOnFibres.homog_map _ hF⟩, rfl⟩
  · rw [map_zero]; exact zero_mem _
  · intro x x' hx hx'; rw [map_add]; exact add_mem hx hx'
  · intro x hx; rw [map_neg]; exact neg_mem hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
