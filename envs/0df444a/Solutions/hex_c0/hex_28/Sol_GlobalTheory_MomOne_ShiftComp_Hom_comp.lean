-- Prove2me | solution 1 for GlobalTheory.MomOne.ShiftComp.Hom.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:10:43.75171+00:00
-- url     : https://prove2.me/submissions/eee059ea-dd71-4f97-bd1e-f7f0e8867c8f

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ShiftComp
namespace Hom
theorem _root_.solution {Φ Ψ : ℂ_[q]⟦X⟧ → ℂ_[q]⟦X⟧} (h : Hom Φ) (h' : Hom Ψ) : Hom (fun f => Φ (Ψ f)) where
  bd f B hf := h.bd _ _ (h'.bd _ _ hf)
  add f g hf hg := by
    rw [h'.add f g hf hg, h.add _ _ (hf.imp fun B hB => h'.bd _ _ hB) (hg.imp fun B hB => h'.bd _ _ hB)]
  mul f g hf hg := by
    rw [h'.mul f g hf hg, h.mul _ _ (hf.imp fun B hB => h'.bd _ _ hB) (hg.imp fun B hB => h'.bd _ _ hB)]
  const c := by rw [h'.const, h.const]
end Hom
end GlobalTheory.MomOne.ShiftComp
