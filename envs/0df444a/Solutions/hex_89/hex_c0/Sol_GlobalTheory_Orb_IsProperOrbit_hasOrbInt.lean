-- Prove2me | solution 1 for GlobalTheory.Orb.IsProperOrbit.hasOrbInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:04.998873+00:00
-- url     : https://prove2.me/submissions/c5e2584d-8c21-4a52-8af1-7a10c6f9cfc6

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_ef.hex_0c.Thm_GlobalTheory_Orb_integrable_descend
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
variable [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H] [dh.IsHaarMeasure] [dt.IsHaarMeasure]
  [dt.IsMulRightInvariant]
namespace GlobalTheory.Orb
namespace IsProperOrbit
theorem _root_.solution (h : IsProperOrbit (cent γ) γ) (hf : Continuous f) (hc : HasCompactSupport f) :
    HasOrbInt dh γ dt f (orbInt dh γ dt f) := by
  obtain ⟨C, hC, h0⟩ := h _ hc
  exact ⟨integrable_descend (isClosed_cent γ) (leftInv_conjFn le_rfl f) (hf.comp (by fun_prop)) hC
    fun x hx => h0 x (subset_tsupport f hx), rfl⟩
end IsProperOrbit
end GlobalTheory.Orb
