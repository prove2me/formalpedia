-- Prove2me | solution 2 for GlobalTheory.LocalApprox.cutAt_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:44:41.200563+00:00
-- url     : https://prove2.me/submissions/332591ac-840e-4d31-90b7-97b913716f71

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Theorems.hex_c7.hex_89.Thm_GlobalTheory_LocalApprox_mix_add
import Theorems.hex_39.hex_5c.Thm_GlobalTheory_LocalApprox_idemE_cons
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_LocalApprox_mt_cutAt
import Theorems.hex_47.hex_74.Thm_GlobalTheory_IdemSupport_mt_inj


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
theorem _root_.solution (V : HSp D) (g : GA D V) {s : Finset (HeightOneSpectrum (𝓞 D.host.F))}
    {v : HeightOneSpectrum (𝓞 D.host.F)} (h : v ∉ s) :
    cutAt V g (Finset.cons v s h) = cutAt V g {v} * cutAt V g s := by
  apply GlobalTheory.IdemSupport.mt_inj
  obtain ⟨h1, h2⟩ := idemE_cons (D := D) h
  rw [GlobalTheory.IdemSupport.mt_mul, mt_cutAt, mt_cutAt, mt_cutAt, h1, mix_add h2]
end GlobalTheory.LocalApprox
