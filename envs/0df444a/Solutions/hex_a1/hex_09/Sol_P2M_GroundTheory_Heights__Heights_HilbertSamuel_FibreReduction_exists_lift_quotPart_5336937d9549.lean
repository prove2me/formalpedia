-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_quotPart_5336937d9549
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:12.601877+00:00
-- url     : https://prove2.me/submissions/a740a18b-f68c-41e2-b245-8799b60b15bb

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_f4.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_liftPoly_fbc32166c0bb
import Theorems.hex_af.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_liftPoly_c01903ab2de4
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ee.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_zero_bab5d903878b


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
theorem _root_.solution [Fact p.Prime] (c : K → ℤ)
    {m : MRingOver (ZMod p) ι ⧸ GenOnFibres.idealOver y (ZMod p)}
    (hm : m ∈ KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p)) c) :
    ∃ m' ∈ KH.quotPart ℤ (GenOnFibres.idealOver y ℤ) c, redRing y p m' = m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, ⟨hc, hF⟩, rfl⟩ := hx
    exact ⟨_, Submodule.subset_span ⟨liftPoly p F, ⟨hc, homog_liftPoly p hF⟩, rfl⟩,
      by rw [redRing_mk, map_liftPoly]⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨m', hm', rfl⟩ := hx'
    exact ⟨m + m', add_mem hm hm', map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    refine ⟨r.val • m, nsmul_mem hm _, ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
