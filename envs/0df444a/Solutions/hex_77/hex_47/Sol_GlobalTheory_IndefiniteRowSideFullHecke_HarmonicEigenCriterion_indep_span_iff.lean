-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.indep_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:15.743186+00:00
-- url     : https://prove2.me/submissions/45170ee6-c6fd-41c2-9c9c-b773641dba6d

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard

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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
theorem _root_.solution (W : Submodule k V) (v : ι → V) :
    (LinearIndependent k v ∧ Submodule.span k (Set.range v) = W) ↔
      ∃ b : Module.Basis ι k W, ∀ i, (b i : V) = v i := by
  constructor
  · rintro ⟨hv, rfl⟩
    exact ⟨Module.Basis.span hv, fun i => by simp⟩
  · rintro ⟨b, hb⟩
    have e : v = W.subtype ∘ b := funext fun i => (hb i).symm
    subst e
    refine ⟨b.linearIndependent.map' _ (Submodule.ker_subtype W), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
