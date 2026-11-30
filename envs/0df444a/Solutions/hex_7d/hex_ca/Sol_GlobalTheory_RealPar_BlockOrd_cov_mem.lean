-- Prove2me | solution 1 for GlobalTheory.RealPar.BlockOrd.cov_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:42:15.264813+00:00
-- url     : https://prove2.me/submissions/db09675e-76a7-4203-bae3-5f31d3c094c2

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Theorems.hex_ea.hex_93.Thm_GlobalTheory_RealPar_BlockOrd_inUJ_iff
import Theorems.hex_ef.hex_7d.Thm_GlobalTheory_RealPar_mem_Upq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Matrix
open GlobalTheory GlobalTheory.RealPar
variable {p q n : ℕ}
namespace GlobalTheory.RealPar
namespace BlockOrd
theorem _root_.solution {e : Ix p q ≃ Fin n} {ε : Fin n → Bool} (h : BlockOrd e ε) (T : GrpData p q) (x : T.G) :
    Matrix.reindex e e ((T.cov x : GL (Ix p q) ℂ) : Mat p q) ∈ UJset ε := by
  show Formalism.REAL.inUJ ε _
  exact (h.inUJ_iff _).mpr ((mem_Upq _).mp (T.cov_mem x))
end BlockOrd
end GlobalTheory.RealPar
