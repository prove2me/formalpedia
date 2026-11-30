-- Prove2me | solution 1 for GlobalTheory.MomOne.ShiftComp.hom_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:56:20.79824+00:00
-- url     : https://prove2.me/submissions/330bad84-9992-4579-8023-fd82bceb9960

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_MomOne_ShiftComp_bd_mulS
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_MomOne_ShiftComp_const_mulS
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_83.hex_78.Thm_GlobalTheory_MomOne_sup_norm_laws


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
theorem _root_.solution (a : ℤ_[q]) : Hom (fun f : ℂ_[q]⟦X⟧ => f.subst (mulS a : ℂ_[q]⟦X⟧)) where
  bd f B hf := (GlobalTheory.MomOne.sup_norm_laws q).2.1 f _ B hf (bd_mulS a) (const_mulS a)
  add f g _ _ := subst_add (HasSubst.of_constantCoeff_zero' (const_mulS a)) f g
  mul f g _ _ := subst_mul (HasSubst.of_constantCoeff_zero' (const_mulS a)) f g
  const c := subst_C c
end GlobalTheory.MomOne.ShiftComp
