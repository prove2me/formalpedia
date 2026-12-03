-- Prove2me | solution 1 for HKOT23.BHH.sparseEntryEmbedding_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:00.745176+00:00
-- url     : https://prove2.me/submissions/b4507721-a4d0-4407-842e-a6e3c7f784aa

import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH











theorem tpeMomentMatrix_full_product {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : HKOT23.MomentIndex d k) :
    HKOT23.tpeMomentMatrix A x y=
      ∏ q : Fin (k+1), A (momentLeftIndices x q) (momentLeftIndices y q)*
        star (A (momentRightIndices x q) (momentRightIndices y q)) := by
  simp only [momentLeftIndices,momentRightIndices,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,HKOT23.tpeMomentMatrix,Matrix.of_apply]









end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Classical in

theorem solution {d D k : ℕ}
    (allowed : Fin D → Fin D → Prop) (restrict : Fin D → Fin d)
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : HKOT23.MomentIndex D k) :
    HKOT23.tpeMomentMatrix (HKOT23.BHH.sparseEntryEmbedding allowed restrict A) x y=
      if HKOT23.BHH.sparseMomentAllowed allowed x y then
        HKOT23.tpeMomentMatrix A (HKOT23.BHH.restrictMomentIndex restrict x) (HKOT23.BHH.restrictMomentIndex restrict y)
      else 0 := by
  classical
  rw [HKOT23.BHH.tpeMomentMatrix_full_product,HKOT23.BHH.tpeMomentMatrix_full_product]
  have hl (z : HKOT23.MomentIndex D k) (q : Fin (k+1)) :
      HKOT23.BHH.momentLeftIndices (HKOT23.BHH.restrictMomentIndex restrict z) q=restrict (HKOT23.BHH.momentLeftIndices z q) := by
    cases q using Fin.cases <;> rfl
  have hr (z : HKOT23.MomentIndex D k) (q : Fin (k+1)) :
      HKOT23.BHH.momentRightIndices (HKOT23.BHH.restrictMomentIndex restrict z) q=restrict (HKOT23.BHH.momentRightIndices z q) := by
    cases q using Fin.cases <;> rfl
  simp_rw [hl,hr]
  have heach (q : Fin (k+1)) :
      HKOT23.BHH.sparseEntryEmbedding allowed restrict A (HKOT23.BHH.momentLeftIndices x q) (HKOT23.BHH.momentLeftIndices y q)*
        star (HKOT23.BHH.sparseEntryEmbedding allowed restrict A (HKOT23.BHH.momentRightIndices x q) (HKOT23.BHH.momentRightIndices y q))=
      if allowed (HKOT23.BHH.momentLeftIndices x q) (HKOT23.BHH.momentLeftIndices y q) ∧
          allowed (HKOT23.BHH.momentRightIndices x q) (HKOT23.BHH.momentRightIndices y q) then
        A (restrict (HKOT23.BHH.momentLeftIndices x q)) (restrict (HKOT23.BHH.momentLeftIndices y q))*
          star (A (restrict (HKOT23.BHH.momentRightIndices x q)) (restrict (HKOT23.BHH.momentRightIndices y q))) else 0 := by
    by_cases hL : allowed (HKOT23.BHH.momentLeftIndices x q) (HKOT23.BHH.momentLeftIndices y q) <;>
      by_cases hR : allowed (HKOT23.BHH.momentRightIndices x q) (HKOT23.BHH.momentRightIndices y q) <;>
        simp [HKOT23.BHH.sparseEntryEmbedding,hL,hR]
  simp_rw [heach]
  by_cases h : HKOT23.BHH.sparseMomentAllowed allowed x y
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro q _
    exact if_pos (h q)
  · rw [if_neg h]
    simp only [HKOT23.BHH.sparseMomentAllowed,not_forall] at h
    obtain ⟨q,hq⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
