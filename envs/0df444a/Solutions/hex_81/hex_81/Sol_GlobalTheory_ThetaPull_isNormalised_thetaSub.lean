-- Prove2me | solution 1 for GlobalTheory.ThetaPull.isNormalised_thetaSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:40.12099+00:00
-- url     : https://prove2.me/submissions/3ebf0b21-1481-4034-a081-4d080545985b

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_ThetaPull_thetaA_splitCentre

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
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution {π : CuspSub E a} (h : IsNormalised π) : IsNormalised (thetaSub π) := by
  rintro _ ⟨φ, hφ, rfl⟩ t g
  change φ.1 (thetaA E a _) = φ.1 (thetaA E a g)
  rw [map_mul, thetaA_splitCentre, h φ hφ]
end GlobalTheory.ThetaPull
