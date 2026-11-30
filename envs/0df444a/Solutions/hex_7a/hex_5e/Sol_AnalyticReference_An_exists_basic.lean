-- Prove2me | solution 1 for AnalyticReference.An.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:33:47.494301+00:00
-- url     : https://prove2.me/submissions/c32b3248-99d4-42ed-8858-8fa62ac2283e

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Theorems.hex_1e.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_genMap_germ_eq
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_inFrameDomain_of_unitAt
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_isUnit_of_unitAt
import Theorems.hex_8e.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_ChartFrames_unitAt_of_isUnit
import Theorems.hex_2c.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_ChartPrimes_genMap_germ_eq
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
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace AnalyticReference.An
theorem _root_.solution (hT : CoordTie ℤ ξ (segreCoord y)) {z : Spec (CommRingCat.of ℂ) ⟶ X}
    {w : (Σ k, J k) → ℂ} (hz : CoordsAt ξ y z w) (h : genPt ξ ⤳ centre z) (V : X.Opens) (hV : centre z ∈ V) :
    ∃ (cc : (k : K) → J k) (f : Ω), InFrameDomain y cc f w ∧ InChart ξ (segreCoord y) cc ⟨centre z, h⟩ ∧
      ∀ p : Cpt ξ, InChart ξ (segreCoord y) cc p → unitAt ξ p f → p.1 ∈ V := by
  obtain ⟨cc, hcc⟩ := hT.cover ⟨centre z, h⟩
  obtain ⟨U, hU, hUiff⟩ := hT.affine cc hcc.1
  have hzU : centre z ∈ U := (hUiff _).2 ⟨h, hcc⟩
  obtain ⟨g, hgV, hzg⟩ := hU.exists_basicOpen_le (V := V) ⟨centre z, hV⟩ hzU
  have hsu : IsUnit (X.presheaf.germ U (centre z) hzU g) := (X.mem_basicOpen g _ hzU).1 hzg
  refine ⟨cc, genMap ξ ⟨centre z, h⟩ (X.presheaf.germ U (centre z) hzU g),
    ChartFrames.inFrameDomain_of_unitAt hT hz h hcc (ChartFrames.unitAt_of_isUnit hsu), hcc, ?_⟩
  intro p hp hpf
  have hpU : p.1 ∈ U := (hUiff p.1).2 ⟨p.2, hp⟩
  have hfp := ChartFrames.genMap_germ_eq g p ⟨centre z, h⟩ hpU hzU
  apply hgV
  rw [X.mem_basicOpen g _ hpU]
  exact ChartFrames.isUnit_of_unitAt hT.gen (by rw [hfp]; exact hpf)
end AnalyticReference.An
