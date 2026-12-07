-- Prove2me | solution 1 for GlobalTheory.LeviHC.CapAlg.qdet_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:05.884841+00:00
-- url     : https://prove2.me/submissions/ecc009f8-4138-40ab-8863-fa2d3d99d015

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
import Definitions.hex_9a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAdjoinStatement
import Definitions.hex_b1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocks
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_LeviHC_MidBlock_comm_qdet
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.CapAlg
open GlobalTheory.LeviHC.MidBlock (stab mem_stab comm_qdet qdet_map)
namespace GlobalTheory.LeviHC.CapAlg
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {k m : ℕ} (h : k = m) (Z : Fin m → Fin m → A) (u : ℂ) :
    Formalism.REAL.qdet (fun p q : Fin k => Z (Fin.cast h p) (Fin.cast h q)) u = Formalism.REAL.qdet Z u := by
  subst h; rfl
end GlobalTheory.LeviHC.CapAlg
