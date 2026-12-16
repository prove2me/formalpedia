-- Prove2me | solution 1 for GlobalTheory.LvT.Built.TrueCols.row_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:25.515703+00:00
-- url     : https://prove2.me/submissions/416e86d2-9402-45ad-abb8-c91a291761a5

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SharpBoundStabilityLatticeColumnChain
import Definitions.hex_a6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColumnWeightTwisted
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChainsStatement
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedChainInitialLatticeCompatibleTrueColumnsStatement
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueColumnsRowSharpBounds
import Theorems.hex_f6.hex_be.Thm_GlobalTheory_LvT_Built_TrueCols_trueColumns_chain_last_step_sharp_bound
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_29.hex_75.Thm_GlobalTheory_LvT_Built_TrueLaws_own_eq
import Theorems.hex_02.hex_51.Thm_GlobalTheory_LvT_TwSharp_tupleChainSharpColumnValuation_of_twisted
import Theorems.hex_83.hex_14.Thm_GlobalTheory_LvT_levelChainSharpColumnValuation_ownChain_iff
import Theorems.hex_49.hex_b1.Thm_GlobalTheory_MomPlace_places
import Theorems.hex_7f.hex_20.Thm_GlobalTheory_Proof_ColumnWeightTwisted_colGeTw_of_tupleChainSharpColumnValuation
import Theorems.hex_78.hex_35.Thm_GlobalTheory_T_twistedChain_initialLattice_compatible_trueColumns


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueLaws
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.TrueCols
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.LvT.Built.TrueCols
theorem _root_.solution : ∀ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X), I.Ok → I.JetsIn → GlobalTheory.LvT.WtSign.BaseSigns B →
    ∀ (l : I.Laws) (l0 : I.Law0 l) (Z : TC.Later B (I.cols l)) (Dx : DivX (I.rec7 l Z)) (u : (I.rec7 l Z).what₂.Word),
      Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp (I.rec7 l Z) u ∧ ∀ w : (I.rec7 l Z).what₂.places.Pl,
        (I.rec7 l Z).what₂.places.resChar w = ((I.rec7 l Z).mem u).A.T → ∀ μ, Formalism.MainNotions.LocalQuadraticParts.UsedT (I.rec7 l Z) μ →
        μ ≠ (I.rec7 l Z).what₂.mu0 → (I.rec7 l Z).what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Nlam (I.rec7 l Z) u w,
        Formalism.MainNotions.WeilJacquetShalikaLaw.ColGeTw (I.tw l l0 Z) u μ w x (-(((I.rec7 l Z).R.m : ℝ) * EatT (I.rec7 l Z) u w)) := by
  intro B X I h hJ hS l l0 Z Dx u
  refine ⟨?_, fun w hw μ _ _ _ x hx => ?_⟩
  · have h0 := trueColumns_chain_last_step_sharp_bound h hJ hS l l0 Z u I.mu0
    rw [← own_eq I l l0 Z u] at h0
    exact (levelChainSharpColumnValuation_ownChain_iff (I.rec7 l Z) u).1 h0
  · have hTw : TupleChainSharpColumnValuation (I.tw l l0 Z) u μ :=
      TwSharp.tupleChainSharpColumnValuation_of_twisted (I.rec7 l Z) u (I.tw l l0 Z) μ (GlobalTheory.T.twistedChain_initialLattice_compatible_trueColumns B X I h l l0 Z u μ)
        (trueColumns_chain_last_step_sharp_bound h hJ hS l l0 Z u μ)
    exact GlobalTheory.Proof.ColumnWeightTwisted.colGeTw_of_tupleChainSharpColumnValuation (I.rec7 l Z) (I.tw l l0 Z) u μ hTw w hw x hx
end GlobalTheory.LvT.Built.TrueCols
