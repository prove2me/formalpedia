-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup.intOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:43.276042+00:00
-- url     : https://prove2.me/submissions/0cfd71d0-c47e-497e-95f3-a862e140cb75

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightBoundSetup
import Theorems.hex_26.hex_0e.Thm_PositivityTheory_AdelicQuotientData_HeightBoundSetup_Setup_fin_sub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.HeightBoundSetup
variable {G Γ : Type*} [MeasurableSpace G]
variable {ν : Measure G} {D : G → ℝ} {H : G → ℂ} {T : ℝ → G → G} {r : Γ → G → G} {c C : ℝ}
open PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
variable (S : Setup ν D H T r c C)
include S
namespace PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
theorem _root_.solution {Φ : G → ℂ} (hΦ : Measurable Φ) {s : Set G} (hs : MeasurableSet s)
    (hsub : s ⊆ bnd D 1 (Real.exp c)) {K : ℝ} (hK : ∀ g ∈ s, ‖Φ g‖ ≤ K) : IntegrableOn Φ s ν :=
  Measure.integrableOn_of_bounded (M := K) (S.fin_sub hsub).ne hΦ.aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (Eventually.of_forall hK))
end PositivityTheory.AdelicQuotientData.HeightBoundSetup.Setup
