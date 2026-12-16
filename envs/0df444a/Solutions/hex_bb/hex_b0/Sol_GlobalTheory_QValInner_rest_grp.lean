-- Prove2me | solution 1 for GlobalTheory.QValInner.rest_grp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:11:46.873125+00:00
-- url     : https://prove2.me/submissions/f7244f93-87eb-46c0-9bbb-0f4c9aef10f9

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepLocalIteratedIntegralProofStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombAwayFromPlaceKeepsVacuumStatement
import Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OtherPlacesConvolutionFiniteAwayOrthogonalStatement
import Definitions.hex_59.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedInnerIntegralAtFirstOfSplitPlaces
import Theorems.hex_b6.hex_91.Thm_GlobalTheory_QValInner_conv_support_mem
import Theorems.hex_1c.hex_17.Thm_P2M_GlobalTheory_QValInner_grpAt_le_grpOff__376043824f20
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_94.hex_da.Thm_GlobalTheory_SeeSaw_PerSumProof_conv
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_2c.hex_f1.Thm_GlobalTheory_T_splitPlace_local_group_closedEmbedding_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QValInner
namespace GlobalTheory.QValInner
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (σ : ℕ) (S : Dbl2 ψ σ) (r : ℕ) (Q : Fin (r + 1) → QStep S),
    Function.Injective (fun i => (Q i).q.v) →
    ∀ a ∈ (conv (List.ofFn fun i : Fin r => (Q i.succ).e₀.mapDomain (Q i.succ).gl₀)).support, a ∈ grpOff S.B.V (· = (Q 0).q.v) := by
  classical
  intro D ψ σ S r Q hinj
  refine conv_support_mem (grpOff S.B.V (· = (Q 0).q.v)).toSubmonoid _ ?_
  intro e he g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  have hr := (GlobalTheory.T.splitPlace_local_group_closedEmbedding_integral D (Q i.succ).k (Q i.succ).q S.B.V _ (Q i.succ).F.G₀ (Q i.succ).gl₀ (Q i.succ).loc₀).2.1
  have ha : (Q i.succ).gl₀ a ∈ grpAt S.B.V (· = (Q i.succ).q.v) := hr ▸ ⟨a, rfl⟩
  refine grpAt_le_grpOff' _ ?_ ha
  rintro p rfl h
  exact Fin.succ_ne_zero i (hinj h)
end GlobalTheory.QValInner
