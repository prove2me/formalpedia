-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.mir.isLat_gLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:39:41.006296+00:00
-- url     : https://prove2.me/submissions/62de5f76-793f-4831-b149-78237c2e1487

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_ae.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexLatticeEqHaarDetStatement
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
import Theorems.hex_84.hex_62.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_mir_mulVec_inv_mulVec
import Theorems.hex_2e.hex_f5.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_mir_mulVec_mulVec_inv
import Theorems.hex_92.hex_f4.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_mir_continuous_mulVec__b43012ab95aa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.mir
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.LeviSmoothness.mir
theorem _root_.solution {m : ℕ} (g : GL (Fin (m + 1)) k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) :
    IsLat (gLat g A) := by
  have e : ((gLat g A : AddSubgroup (Fin (m + 1) → k)) : Set (Fin (m + 1) → k)) =
      (fun x => (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) *ᵥ x) '' (A : Set (Fin (m + 1) → k)) := by
    ext x
    constructor
    · intro hx
      exact ⟨_, hx, mulVec_mulVec_inv g x⟩
    · rintro ⟨y, hy, rfl⟩
      show ((g⁻¹ : GL (Fin (m + 1)) k) : Matrix (Fin (m + 1)) (Fin (m + 1)) k) *ᵥ _ ∈ A
      rw [mulVec_inv_mulVec]; exact hy
  refine ⟨?_, ?_⟩
  · rw [e]; exact hA.1.image (continuous_mulVec' _)
  · exact hA.2.preimage (continuous_mulVec' _)
end PositivityTheory.RgUd.Form.LeviSmoothness.mir
