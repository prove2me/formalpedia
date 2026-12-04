-- Prove2me | solution 1 for GlobalTheory.DiscSpec.isCsd_of_isSpehOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:13:03.850683+00:00
-- url     : https://prove2.me/submissions/f786dd8a-9238-43ef-9611-180cb9b12702

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_d9.hex_84.Thm_GlobalTheory_ThetaPull_isCsd_of_iso
import Theorems.hex_81.hex_81.Thm_GlobalTheory_ThetaPull_isNormalised_thetaSub
import Theorems.hex_8e.hex_5f.Thm_GlobalTheory_ThetaPull_isSpehOf_thetaSub
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
namespace GlobalTheory.DiscSpec
theorem _root_.solution (H : GlobalTheory.Published.DiscreteSpectrumGL) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {N a d : ℕ} (hN : 1 ≤ N) {V : Submodule ℂ (GlobalTheory.CuspRep.Sm E N)} (hV : GlobalTheory.UnitaryBC.IsDiscrete V)
    (hc : GlobalTheory.UnitaryBC.IsCsdGL V) {π : GlobalTheory.CuspRep.CuspSub E a} (hπ : GlobalTheory.DiscSpec.IsNormalised π)
    (h : GlobalTheory.DiscSpec.IsSpehOf V π d) : π.IsCsd :=
  GlobalTheory.ThetaPull.isCsd_of_iso (H.iso hN hV (GlobalTheory.ThetaPull.isNormalised_thetaSub hπ) hπ
    (GlobalTheory.ThetaPull.isSpehOf_thetaSub hV.stable hc h) h)
end GlobalTheory.DiscSpec
