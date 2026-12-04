-- Prove2me | solution 1 for GlobalTheory.Mem.LamMul.det_dd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:21.989533+00:00
-- url     : https://prove2.me/submissions/3e2c5413-2f9c-4e60-aaed-61dc2673f231

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LamMul
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (O : Subring F) (ε : Γ)
variable {v O ε}
omit [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.Mem.LamMul
theorem _root_.solution {r c : ℕ} (K : Matrix (Fin (r + c)) (Fin (r + c)) O) :
    (bDD (K.map O.subtype)).det = (((K.submatrix (Fin.natAdd r) (Fin.natAdd r)).det : O) : F) := by
  show _ = O.subtype _
  rw [RingHom.map_det]
  rfl
end GlobalTheory.Mem.LamMul
