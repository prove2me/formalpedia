-- Prove2me | solution 1 for GlobalTheory.Orb.hasQuotInt_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:20.14677+00:00
-- url     : https://prove2.me/submissions/ced1da2f-53d6-4c9f-a7b7-725e9341deef

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_Orb_quotMeas_map
import Theorems.hex_1d.hex_df.Thm_GlobalTheory_Orb_measurableEmbedding_quotMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H H' : Type} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
variable [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H]
  [BorelSpace H] [IsTopologicalGroup H'] [SecondCountableTopology H'] [LocallyCompactSpace H'] [T2Space H']
  [MeasurableSpace H'] [BorelSpace H'] (e : H ≃ₜ* H') {T : Subgroup H} {T' : Subgroup H'}
  (h : ∀ x, e x ∈ T' ↔ x ∈ T) (hT : IsClosed (T : Set H)) (dt : Measure T) [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant] (dh : Measure H) [SFinite dh] [dh.IsMulLeftInvariant]
include hT
namespace GlobalTheory.Orb
theorem _root_.solution {φ : H' → ℂ} (hi : LeftInv T' φ) (c : ℂ) :
    (HasQuotInt T' (dt.map (subEquiv e h)) (dh.map e) φ c ↔ HasQuotInt T dt dh (φ ∘ e) c) ∧
      quotInt T' (dt.map (subEquiv e h)) (dh.map e) φ = quotInt T dt dh (φ ∘ e) := by
  have e1 : descend T' φ ∘ quotMap e h = descend T (φ ∘ e) := funext fun q => by
    conv_lhs => rw [← Quotient.out_eq q]
    exact hi.descend_mk (e q.out)
  have e2 : quotInt T' (dt.map (subEquiv e h)) (dh.map e) φ = quotInt T dt dh (φ ∘ e) := by
    rw [quotInt, quotMeas_map e h hT, (measurableEmbedding_quotMap e h).integral_map, quotInt, ← e1]
    rfl
  refine ⟨and_congr ?_ (by rw [e2]), e2⟩
  rw [quotMeas_map e h hT, (measurableEmbedding_quotMap e h).integrable_map_iff, e1]
end GlobalTheory.Orb
