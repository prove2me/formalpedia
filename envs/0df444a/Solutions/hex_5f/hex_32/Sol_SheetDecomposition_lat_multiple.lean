-- Prove2me | solution 1 for SheetDecomposition.lat_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:24:26.613168+00:00
-- url     : https://prove2.me/submissions/6acf3d0a-9cfc-4b80-a1ae-dc0cc40f1054

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_e8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLatticeEmbedding
import Definitions.hex_41.hex_a0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolLevel
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {e : Λ →ₗ[𝓞 E] (Fin N → E)}
namespace SheetDecomposition
theorem _root_.solution (hL : IsLat (LinearMap.range e)) (v : Fin N → E) : ∃ (s : (𝓞 E)⁰) (x : Λ), s • v = e x := by
  obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span (𝓞 E)⁰ E
    (LinearMap.range e : Set (Fin N → E)) v (hL.2 ▸ Submodule.mem_top)
  rw [Submodule.span_eq] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨s, x, hx.symm⟩
end SheetDecomposition
