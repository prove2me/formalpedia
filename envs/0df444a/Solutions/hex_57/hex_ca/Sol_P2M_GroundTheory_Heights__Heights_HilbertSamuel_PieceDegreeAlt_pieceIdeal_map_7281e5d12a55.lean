-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PieceDegreeAlt_pieceIdeal_map_7281e5d12a55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:12.568307+00:00
-- url     : https://prove2.me/submissions/46780eec-995d-45ab-aab7-baeb693c1322

import Mathlib
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_27.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConjIntNum
import Definitions.hex_21.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEmbeddingWeight
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_bc.hex_ce.Def_GroundTheory_GlobalFields_ComplexMultiplication_ExistsRingEquivExtendOfIsTranscendenceBasis
import Definitions.hex_98.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceDegree
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [Algebra F Ω]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
theorem _root_.solution (y : (Σ k, ι k) → Ω) (s : F →+* ℂ) (τ : ℂ ≃+* ℂ) :
    (pieceIdeal y s).map (MvPolynomial.map (τ : ℂ →+* ℂ)) = pieceIdeal y ((τ : ℂ →+* ℂ).comp s) := by
  have hint : (τ : ℂ →+* ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hmm : ∀ g : MRing ι, MvPolynomial.map (τ : ℂ →+* ℂ) (MvPolynomial.map (Int.castRingHom ℂ) g) = MvPolynomial.map (Int.castRingHom ℂ) g := by
    intro g
    rw [MvPolynomial.map_map, hint]
  rw [pieceIdeal, pieceIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span]
  congr 1
  · congr 1
    exact RingHom.ext hmm
  · congr 1
    ext f
    constructor
    · rintro ⟨_, ⟨d, g, g', θ, hg, hg', hgg, rfl⟩, rfl⟩
      refine ⟨d, g, g', θ, hg, hg', hgg, ?_⟩
      rw [map_sub, map_mul, map_C, hmm, hmm]
      rfl
    · rintro ⟨d, g, g', θ, hg, hg', hgg, rfl⟩
      refine ⟨_, ⟨d, g, g', θ, hg, hg', hgg, rfl⟩, ?_⟩
      rw [map_sub, map_mul, map_C, hmm, hmm]
      rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.PieceDegreeAlt
