-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLB.ddp_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:47.136167+00:00
-- url     : https://prove2.me/submissions/e3cf98fc-c5b2-4794-8c12-461385bec5a7

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Theorems.hex_43.hex_da.Thm_Formalism_FourierDecayAlt_P_TLB_opApply_append
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_TLB_opOrder_append
import Theorems.hex_b6.hex_76.Thm_Formalism_FourierDecayAlt_P_TLB_rho_add
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_25.hex_3c.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_rho_add
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_ea.hex_69.Thm_NFOne_nf
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TLB
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {nf : ℕ} {fib : Fin nf → B.Mat k r → C6.EndH Wp Wq}
    {L : Finset (Fin (r + 2))} {o κ : ℕ} {Θ₁ Θ₂ : B.DiffOp k r Wp Wq}
    (h₁ : C6.InDDPlus D fib L o κ Θ₁) (h₂ : C6.InDDPlus D fib L o κ Θ₂) :
    C6.InDDPlus D fib L o κ (Θ₁ ++ Θ₂) := by
  obtain ⟨s1, c1, t1⟩ := h₁
  obtain ⟨s2, c2, t2⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rcases List.mem_append.mp hT with h | h
    · exact s1 T h
    · exact s2 T h
  · intro p hp f hf g hg
    have hf1 : B.CkOn (B.opOrder Θ₁ : ℕ∞) (B.GV k r) f :=
      B5.ckOn_mono (by rw [opOrder_append]; exact_mod_cast le_max_left _ _) hf
    have hf2 : B.CkOn (B.opOrder Θ₂ : ℕ∞) (B.GV k r) f :=
      B5.ckOn_mono (by rw [opOrder_append]; exact_mod_cast le_max_right _ _) hf
    have hsum : B.opApply (Θ₁ ++ Θ₂) f = fun x => B.opApply Θ₁ f x + B.opApply Θ₂ f x :=
      funext (opApply_append Θ₁ Θ₂ f)
    rw [opApply_append, c1 p hp f hf1 g hg, c2 p hp f hf2 g hg, hsum, rho_add]
  · intro T hT
    rcases List.mem_append.mp hT with h | h
    · exact t1 T h
    · exact t2 T h
end Formalism.FourierDecayAlt.P.TLB
