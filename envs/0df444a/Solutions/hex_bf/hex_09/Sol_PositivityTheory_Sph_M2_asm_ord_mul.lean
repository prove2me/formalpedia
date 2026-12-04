-- Prove2me | solution 1 for PositivityTheory.Sph.M2.asm_ord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:31:28.239904+00:00
-- url     : https://prove2.me/submissions/fe2c66b7-8443-4992-8144-32dc9fb3e492

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_c5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeConjModularCharacterStatement
import Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
import Theorems.hex_88.hex_f0.Thm_PositivityTheory_Sph_M2_asm_ordL_mul
import Theorems.hex_8b.hex_29.Thm_PositivityTheory_Sph_M2_asmT_mul
import Theorems.hex_f1.hex_ae.Thm_PositivityTheory_Sph_M2_asmT_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {c : L →+* L} {m : ℕ}
namespace PositivityTheory.Sph.M2
theorem _root_.solution {a b : GL (Fin m ⊕ Fin m) L} (ha : a ∈ PW L c m) (hb : b ∈ PW L c m) :
    ordL (asmT (a * b)).det = ordL (asmT a).det + ordL (asmT b).det := by
  rw [asmT_mul a hb, det_mul, asm_ordL_mul (asmT_det_ne ha) (asmT_det_ne hb)]
end PositivityTheory.Sph.M2
