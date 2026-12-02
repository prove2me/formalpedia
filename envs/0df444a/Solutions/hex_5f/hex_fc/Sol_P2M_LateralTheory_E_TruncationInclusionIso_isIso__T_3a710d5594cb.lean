-- Prove2me | solution 1 for P2M_LateralTheory_E_TruncationInclusionIso_isIso__T_3a710d5594cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:09:06.846968+00:00
-- url     : https://prove2.me/submissions/a27a62f4-4b0f-4f69-ab6a-ccba25aba268

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_ed.hex_34.Thm_P2M_LateralTheory_E_TruncationInclusionIso__T_f_fc86e828ee33

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
local notation "eG" => ComplexShape.embeddingUpIntGE
namespace LateralTheory.E.TruncationInclusionIso
theorem _root_.solution (K : CochainComplex C ℤ) {a i : ℤ} (h : a ≤ i) : IsIso ((ιT K a).f i) := by
  rw [ιT_f K a (f_toNat h)]; infer_instance
end LateralTheory.E.TruncationInclusionIso
