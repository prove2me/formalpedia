-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_dOpBracket_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:15.52741+00:00
-- url     : https://prove2.me/submissions/6f8ba306-b783-49b3-958a-5e9ccc59a7e5

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_24.hex_b9.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_lie_bracket
import Theorems.hex_f7.hex_d7.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_exp_inv
import Theorems.hex_72.hex_b1.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_conj_hasDeriv
import Theorems.hex_da.hex_3f.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_op_hasDeriv
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hP : Formalism.FourierDecayAlt.Qr.PiExp) (hL : Formalism.FourierDecayAlt.Qr.DOpLin) (hAd : Formalism.FourierDecayAlt.Qr.DOpAd) :
    Formalism.FourierDecayAlt.Qr.DOpBracket := by
  intro W _ _ _ k r z π hπ X Y hX hY
  have hbr := LieBracketMultiplication.lie_bracket hX hY
  refine ⟨hbr, ?_⟩
  let Λ₀ : LieBracketMultiplication.lieSub k r z →ₗ[ℝ] (W →L[ℂ] W) :=
    { toFun := fun U => dOp π U.1
      map_add' := fun U V => (hL W k r z π hπ U.1 V.1 U.2 V.2).1
      map_smul' := fun s U => by
        show dOp π (s • U.1) = s • dOp π U.1
        rw [LieBracketMultiplication.real_smul]
        exact (hL W k r z π hπ U.1 U.1 U.2 U.2).2 s }
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend Λ₀
  have hΛ' : ∀ U : Mx k r, InLieW k r z U → Λ U = dOp π U := fun U hU =>
    LinearMap.congr_fun hΛ (⟨U, hU⟩ : LieBracketMultiplication.lieSub k r z)
  have h1 := (LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (LieBracketMultiplication.conj_hasDeriv X Y)
  have h2 := LieBracketMultiplication.op_hasDeriv (dOp π X) (dOp π Y)
  have e : (LinearMap.toContinuousLinearMap Λ) ∘
      (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X) * Y * NormedSpace.exp ((s : ℂ) • (-X))) =
      fun s : ℝ => NormedSpace.exp (s • dOp π X) * dOp π Y * NormedSpace.exp (s • (-dOp π X)) := by
    funext s
    have e1 : (s : ℂ) • (-X) = ((-s : ℝ) : ℂ) • X := by
      rw [Complex.ofReal_neg, neg_smul, smul_neg]
    have e2 : s • (-dOp π X) = (-s) • dOp π X := by rw [neg_smul, smul_neg]
    have h3 := hAd W k r z π hπ Y hY _ (exp_uw hX s)
    show Λ (NormedSpace.exp ((s : ℂ) • X) * Y * NormedSpace.exp ((s : ℂ) • (-X))) = _
    rw [e1, ← LieBracketMultiplication.exp_inv, hΛ' _ h3.2.1, h3.2.2, LieBracketMultiplication.exp_inv, hP W k r z π hπ X hX, hP W k r z π hπ X hX, e2,
      mul_assoc]
    rfl
  rw [e] at h1
  have h4 := h1.unique h2
  rw [← hΛ' _ hbr]
  exact h4
end Formalism.FourierDecayAlt.P
