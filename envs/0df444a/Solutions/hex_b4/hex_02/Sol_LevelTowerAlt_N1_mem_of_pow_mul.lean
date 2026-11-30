-- Prove2me | solution 1 for LevelTowerAlt.N1.mem_of_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:32.523608+00:00
-- url     : https://prove2.me/submissions/46e517a6-d1dc-4057-868e-cf209b634164

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}
namespace LevelTowerAlt.N1
theorem _root_.solution {p : Cpt ξ} {f u : Ω} (hf : unitAt ξ p f) {n : ℕ} (h : f ^ n * u ∈ regAt ξ p) :
    u ∈ regAt ξ p := by
  obtain ⟨h0, h1, h2⟩ := hf
  have h3 : u = (f⁻¹) ^ n * (f ^ n * u) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  rw [h3]
  exact Subring.mul_mem _ (Subring.pow_mem _ h2 n) h
end LevelTowerAlt.N1
