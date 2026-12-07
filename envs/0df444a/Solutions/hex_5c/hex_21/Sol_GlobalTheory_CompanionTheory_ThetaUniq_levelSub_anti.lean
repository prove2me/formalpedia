-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.levelSub_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:27.483437+00:00
-- url     : https://prove2.me/submissions/8d1f15e4-db74-4efa-9698-f2fc3f5291a8

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution (F : Type) [Field F] [NumberField F] (κ : Type) {M N : ℕ} (h : M ∣ N) :
    levelSub F κ N ≤ levelSub F κ M := by
  obtain ⟨r, rfl⟩ := h
  intro x hx i
  obtain ⟨u, hu, e⟩ := hx i
  exact ⟨r • u, nsmul_mem (show u ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F from hu) _, by rw [e, mul_smul]⟩
end GlobalTheory.CompanionTheory.ThetaUniq
