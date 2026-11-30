-- Prove2me | solution 1 for MassDataIdxStIm.span_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:11.274496+00:00
-- url     : https://prove2.me/submissions/b92b3103-ea40-4b0d-b450-3efaac9bfb70

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_f0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlagC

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
namespace MassDataIdxStIm
theorem _root_.solution (c : Fin m → K) (hc : ∀ b, c b ≠ 0) (v : Fin m → n → K) (s : Set (Fin m)) :
    Submodule.span K ((fun b => c b • v b) '' s) = Submodule.span K (v '' s) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have e : v b = (c b)⁻¹ • (c b • v b) := by rw [smul_smul, inv_mul_cancel₀ (hc b), one_smul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
end MassDataIdxStIm
