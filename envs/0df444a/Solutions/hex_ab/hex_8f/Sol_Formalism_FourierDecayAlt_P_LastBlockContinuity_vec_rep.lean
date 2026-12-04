-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LastBlockContinuity.vec_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:17.612578+00:00
-- url     : https://prove2.me/submissions/d548d665-1e42-4a41-a58e-3c730e9935da

import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_ba.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBTAsm
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Theorems.hex_00.hex_4c.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_lastBlock_decay
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_exists_hMat
import Theorems.hex_2d.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_hMat_rev
import Theorems.hex_45.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_append
import Theorems.hex_c1.hex_52.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_long
import Theorems.hex_cf.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_rev
import Theorems.hex_b1.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_fubini_head_last_part
import Theorems.hex_1a.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBJ_long_orbital_integral_multiple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
namespace Formalism.FourierDecayAlt.P.LastBlockContinuity
theorem _root_.solution (β : ℂ) (hβ : β ≠ 0) {n : ℕ} (Ψ : G.Mat n → V) (hΨ : PBJ.KCls Ψ) (h : C.LPt)
    (hh : ∀ b ∈ h, 1 ≤ b.1 ∧ b.2 ≠ 0) (m : ℕ) (hn : D.ptSize h + (m + 1) = n) :
    ∃ (κ : ℂ) (Ψ' : G.Mat (m + 1) → V), κ ≠ 0 ∧
      (∀ a : ℝ, ∃ K : ℝ, Continuous Ψ' ∧ ∀ Z, ‖Ψ' Z‖ ≤ K * (1 + ‖Z‖) ^ (-a)) ∧
      ∀ c : ℂ, c ≠ 0 → ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), U.hMat σ d = D.ptMatN (h ++ [(m + 1, c)]) n →
        U.PhiTop (p := n) (s := 0) β σ d Ψ (fun x => x.elim0) = κ • G.OmLong β m Ψ' c := by
  subst hn
  obtain ⟨σh, dh, hdh, hMh⟩ := PBJ.Asm.exists_hMat h hh
  obtain ⟨κ, hκ, hL⟩ := PBJ.long_orbital_integral_multiple β hβ m
  refine ⟨κ⁻¹, U.PhiTop (p := D.ptSize h) (s := m + 1) β σh dh Ψ, inv_ne_zero hκ,
    fun a => lastBlock_decay β _ _ (by omega) σh dh hdh Ψ hΨ a, ?_⟩
  intro c hc σ d hM
  have hMb : U.hMat (Fin.revPerm : Equiv.Perm (Fin (m + 1))) (fun _ => c) =
      D.ptMatN [(m + 1, c)] (D.ptSize [(m + 1, c)]) := by
    rw [PBJ.Asm.hMat_rev]; exact (PBJ.Asm.ptMatN_long (m + 1) c).symm
  have hM' : U.hMat σ d = U.blk2 (U.hMat σh dh) 0 0 (U.hMat Fin.revPerm (fun _ => c)) := by
    rw [hM, hMh, hMb]; exact PBJ.Asm.ptMatN_append h [(m + 1, c)]
  rw [PBJ.fubini_head_last_part β (D.ptSize h) (m + 1) σ d σh dh Fin.revPerm (fun _ => c) V Ψ hdh (fun _ => hc) hM' hΨ]
  have hz := hL Fin.revPerm (fun _ => c) c V (U.PhiTop (p := D.ptSize h) (s := m + 1) β σh dh Ψ) hc
    (PBJ.Asm.hMat_rev _ c)
  rw [hz, smul_smul, inv_mul_cancel₀ hκ, one_smul]
end Formalism.FourierDecayAlt.P.LastBlockContinuity
