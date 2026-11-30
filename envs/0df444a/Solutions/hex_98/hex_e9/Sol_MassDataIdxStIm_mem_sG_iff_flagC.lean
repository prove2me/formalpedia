-- Prove2me | solution 1 for MassDataIdxStIm.mem_sG_iff_flagC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:01:45.592569+00:00
-- url     : https://prove2.me/submissions/9d075995-14ad-45c7-84f5-055dcad51edf

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC
import Theorems.hex_06.hex_71.Thm_MassDataIdxStIm_colFlag_eq
import Theorems.hex_d1.hex_6c.Thm_MassDataIdxStIm_rowFlag_eq
import Theorems.hex_cb.hex_4b.Thm_MassDataIdxStIm_colFlag_iff
import Theorems.hex_1f.hex_67.Thm_MassDataIdxStIm_mem_sG_iff_flags
import Theorems.hex_c5.hex_f6.Thm_MassDataIdxStIm_rowFlag_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
variable {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (g : GL (Idx r k) K) :
    g ∈ sG K r k ↔ FlagC (g : Matrix (Idx r k) (Idx r k) K) (fun b => Pi.single (pe (k := k) b) (1 : K)) ∧
      FlagC ((g⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K)ᵀ (fun b => Pi.single (pf (k := k) b) (1 : K)) := by
  rw [mem_sG_iff_flags, ← colFlag_eq, ← rowFlag_eq, colFlag_iff, rowFlag_iff]
end MassDataIdxStIm
