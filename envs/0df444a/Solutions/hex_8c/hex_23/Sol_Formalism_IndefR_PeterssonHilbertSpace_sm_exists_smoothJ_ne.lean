-- Prove2me | solution 1 for Formalism.IndefR.PeterssonHilbertSpace.sm_exists_smoothJ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:56:27.779845+00:00
-- url     : https://prove2.me/submissions/d2df4fb1-9676-4828-b916-4362979979e3

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_c8.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_Garding
import Definitions.hex_bc.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_KFiniteSmoothVectors_DenseWeakVectors
import Definitions.hex_43.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselDerivatives_ExpSup
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Theorems.hex_d1.hex_df.Thm_PI_KFinSmoothW_dense_weak_vectors
import Theorems.hex_28.hex_df.Thm_PI_KFinSmoothW_garding_vectors_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.PeterssonHilbertSpace
theorem _root_.solution (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (hσ : PI.UpqRep.IsURepOn (PI.UpqRep.UJset ε) σ) :
    ∃ w : H, w ≠ 0 ∧ PI.KFinSmoothW.SmoothJ ε σ w := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨Φ, hΦ, hΦc, -, hle⟩ := PI.KFinSmoothW.dense_weak_vectors n ε H σ hσ (ℂ ∙ x) inferInstance
  refine ⟨PI.KFinSmoothW.gv ε σ Φ x, ?_, PI.KFinSmoothW.garding_vectors_smooth n ε H σ hσ Φ hΦ hΦc x⟩
  intro h0
  have h1 := hle x (Submodule.mem_span_singleton_self x)
  rw [h0, zero_sub, norm_neg] at h1
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  linarith
end Formalism.IndefR.PeterssonHilbertSpace
