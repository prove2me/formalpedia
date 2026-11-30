-- Prove2me | solution 1 for GlobalTheory.InvIdem.continuousAt_invS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:51.099175+00:00
-- url     : https://prove2.me/submissions/2e1561ed-343d-43b9-a669-67030896a49d

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS
import Theorems.hex_64.hex_8a.Thm_GlobalTheory_InvIdem_continuous_ci
import Theorems.hex_51.hex_74.Thm_GlobalTheory_InvIdem_continuous_cf
import Theorems.hex_ea.hex_9a.Thm_GlobalTheory_InvIdem_continuous_sglI
import Theorems.hex_38.hex_ef.Thm_GlobalTheory_InvIdem_continuous_sglF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.InvIdem
variable {F : Type} [Field F] [NumberField F]
variable {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))}
namespace GlobalTheory.InvIdem
theorem _root_.solution {y : AF F} (h1 : ∀ w ∈ S₁, ci w y ≠ 0) (h2 : ∀ v ∈ S₂, cf v y ≠ 0) :
    ContinuousAt (invS S₁ S₂) y := by
  unfold invS
  refine ContinuousAt.add ?_ ?_
  · exact tendsto_finset_sum S₁ fun w hw =>
      ((continuous_sglI w).continuousAt.comp ((continuousAt_inv₀ (h1 w hw)).comp (continuous_ci w).continuousAt))
  · exact tendsto_finset_sum S₂ fun v hv =>
      ((continuous_sglF v).continuousAt.comp ((continuousAt_inv₀ (h2 v hv)).comp (continuous_cf v).continuousAt))
end GlobalTheory.InvIdem
