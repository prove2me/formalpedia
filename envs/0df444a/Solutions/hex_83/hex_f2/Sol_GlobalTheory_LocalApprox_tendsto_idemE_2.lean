-- Prove2me | solution 2 for GlobalTheory.LocalApprox.tendsto_idemE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:48:20.96882+00:00
-- url     : https://prove2.me/submissions/40ce8894-9c70-4440-ae9f-7d1f426949ef

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_d4.hex_41.Thm_GlobalTheory_LocalApprox_tendsto_indA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
namespace GlobalTheory.LocalApprox
theorem _root_.solution : Tendsto (idemE D) atTop (𝓝 (algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 1))) := by
  have hc1 : Continuous (fun a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F => pairA D.host.F 0 a) :=
    Continuous.prodMk continuous_const continuous_id
  have hc2 : Continuous (algebraMap (AF D.host.F) (AE D)) := by
    have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
    exact (continuous_id.smul continuous_const).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm
  exact ((hc2.comp hc1).tendsto _).comp (tendsto_indA D.host.F)
end GlobalTheory.LocalApprox
