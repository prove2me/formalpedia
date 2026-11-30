-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.PT.coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:35:09.890056+00:00
-- url     : https://prove2.me/submissions/103b4634-76a4-4674-a133-205f52c73b40

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.TL
namespace PT
theorem _root_.solution {d : ℕ} {f : ℂ → A} {c : A} (h : PT d f c) :
    ∃ a : Fin (d + 1) → A, a (Fin.last d) = c ∧ ∀ s, f s = ∑ j : Fin (d + 1), s ^ (j : ℕ) • a j := by
  induction h with
  | const c => exact ⟨fun _ => c, rfl, fun s => by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨a1, h1, e1⟩ := ih1
    obtain ⟨a2, h2, e2⟩ := ih2
    exact ⟨a1 + a2, by simp [h1, h2], fun s => by simp [e1, e2, Finset.sum_add_distrib, smul_add]⟩
  | up _ ih =>
    obtain ⟨a, h1, e1⟩ := ih
    refine ⟨Fin.snoc (α := fun _ => A) a 0, by simp, fun s => ?_⟩
    rw [Fin.sum_univ_castSucc, e1]
    simp
  | mulS _ ih =>
    obtain ⟨a, h1, e1⟩ := ih
    refine ⟨Fin.cons (α := fun _ => A) 0 a, ?_, fun s => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, h1]
    · dsimp only
      rw [Fin.sum_univ_succ, e1, Finset.smul_sum]
      simp [smul_smul, pow_succ']
end PT
end Formalism.FourierDecayAlt.TL
