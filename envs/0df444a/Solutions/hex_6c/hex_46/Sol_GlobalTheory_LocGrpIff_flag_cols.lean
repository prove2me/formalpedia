-- Prove2me | solution 1 for GlobalTheory.LocGrpIff.flag_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T04:58:14.139797+00:00
-- url     : https://prove2.me/submissions/f0c723f2-d11a-4ced-b667-7cfb1308f479

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRootExchangeParabolicAndFourierJacobiIffEntri
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizesSelfDualIffFrameMatrixStabilizes
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_10.hex_9a.Thm_Formalism_FourierDecayAlt_P_S3x5_exists_B
import Theorems.hex_f3.hex_4e.Thm_Formalism_IndefR_Bridge_ClassPres_linInd
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_16.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_linInd
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_33.hex_ff.Thm_GlobalTheory_BesselChar_mem_NFlag_iff
import Theorems.hex_ce.hex_51.Thm_GlobalTheory_MixPer_Decomp_exists_B
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_MixPer_Decomp_linInd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
noncomputable section
open GlobalTheory GlobalTheory.LocGrpIff
open GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.LocGrpIff
theorem _root_.solution {g : GA D S} (hg : g ∈ flagN d) : ∃ (T : Mx D ρ ρ) (B : Mx D ρ S₀.rank), GlobalTheory.BesselChar.StrictUp T ∧
    (mt S g - 1) ⬝ d.jX = d.jX ⬝ T ∧ (mt S g - 1) ⬝ d.j0 = d.jX ⬝ B := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := (GlobalTheory.BesselChar.mem_NFlag_iff S d.e (GlobalTheory.MixPer.Decomp.linInd d) g).1 hg
  obtain ⟨B, hB⟩ := GlobalTheory.MixPer.Decomp.exists_B d h2
  have h1' : mt S g ⬝ d.jX = d.jX + d.jX ⬝ T := h1
  refine ⟨T, B, hT, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, h1', add_sub_cancel_left]
  · rw [Matrix.sub_mul, Matrix.one_mul, hB, add_sub_cancel_left]
end GlobalTheory.LocGrpIff
