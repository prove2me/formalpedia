-- Prove2me | solution 1 for PositivityTheory.Sph.M2.asm_ord_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:10:16.675828+00:00
-- url     : https://prove2.me/submissions/77bf4715-48c1-499d-a7e6-e1ab2d0cec56

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_c5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeConjModularCharacterStatement
import Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
import Theorems.hex_6a.hex_2b.Thm_PositivityTheory_Sph_M2_asm_ordL_unit
import Theorems.hex_25.hex_74.Thm_PositivityTheory_Sph_M2_asmT_det_mul_inv
import Theorems.hex_03.hex_0d.Thm_PositivityTheory_Sph_M2_asmT_det_int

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
theorem _root_.solution {k : GL (Fin m ⊕ Fin m) L} (hk : k ∈ KPW L c m) : ordL (asmT k).det = 0 :=
  asm_ordL_unit (asmT_det_int hk.2.2) (asmT_det_int (inv_mem hk.2.2)) (asmT_det_mul_inv hk.1)
end PositivityTheory.Sph.M2
