-- Prove2me | solution 1 for GlobalTheory.BesselMove.sig_TK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:28.339576+00:00
-- url     : https://prove2.me/submissions/b92f05c1-1353-43e8-b3f4-da6be72b7f57

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Theorems.hex_78.hex_78.Thm_P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf
import Theorems.hex_49.hex_e4.Thm_GlobalTheory_SmMapAct_SemiBd_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R : Rep k r}
namespace GlobalTheory.BesselMove
theorem _root_.solution (hR : IsURepOn (GG k r) R.σ) {g : MM k r} (hg : g ∈ GG k r) {v : R.H} (hv : v ∈ R.TK) :
    R.σ g v ∈ R.TK := by
  unfold Rep.TK at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, v₀, hv₀, rfl⟩ := hx
    exact Submodule.subset_span ⟨g * a, mul_mem' hg ha, v₀, hv₀, (sig_mul hR hg ha v₀).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
end GlobalTheory.BesselMove
