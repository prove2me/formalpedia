-- Prove2me | solution 1 for GlobalTheory.AdForm.MovedLaw.exists_move_of_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:33:24.638498+00:00
-- url     : https://prove2.me/submissions/fdce6c7d-604a-4a70-a610-8cd8e6f1c3a9

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_66.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChainMoveCharactersEqRhoUpToBase
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Definitions.hex_29.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalMoveClassRepIffLocalConditions
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
import Definitions.hex_45.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDatumLawBetweenBasePointsMovedPoints
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_AdForm_MovedLaw_of_mem_ratAt
import Theorems.hex_d8.hex_52.Thm_GlobalTheory_AdForm_MovedLaw_ratAt_of_pt
import Theorems.hex_b5.hex_b1.Thm_GlobalTheory_AdForm_MovedLaw_act_eq
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_AdForm_MovedLaw_cosetIn_act_congr
import Theorems.hex_b2.hex_56.Thm_CCRuleCW_act_eq
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_2f.hex_ca.Thm_GlobalTheory_Mem_Col2_IsPtOf_of_extTo
import Theorems.hex_7e.hex_61.Thm_GlobalTheory_Mem_Col2_RatFrPt_exists_isPtOf_of_rat
import Theorems.hex_91.hex_5d.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_LocForm_conds_of_pts
import Theorems.hex_1c.hex_78.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_LocForm_pt_of_conds
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.MovedLaw
open Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
set_option maxHeartbeats 1000000
namespace GlobalTheory.AdForm.MovedLaw
theorem _root_.solution (hI : I.Ok) {u : B.Word} {a : I.ι} {i : ℕ} {Ch : Type} {chOf : (I.stp u a i).Cl → Ch}
    {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N i) → B.host.E)} {U : Ch → Subgroup (TC.GA B (B.R.N i))} {chi : ∀ β, U β →* ℂˣ}
    {y : (I.stp u a i).Cl → TC.GA B (B.R.N i)} {st : ∀ c, (I.stp u a i).Stab c → GL (Fin (B.R.N i)) B.host.E}
    {k : Ch → TC.GA B (B.R.N i)} (hR : I.Reads u a i chOf Lb U chi y st k) (c : (I.stp u a i).Cl) (x : U (chOf c))
    (hx : x.1 ∈ UAd B.sp.cm (B.R.N i)) (hr : ∀ P ∈ I.Q a, x.1 ∈ ratAt B.host.F (B.R.N i) P) (p : (I.stp u a i).D c.1)
    (hp : TC.PtOf (k (chOf c)) p.1.1) (hc : cosetIn ((I.stp u a i).rep c) = cosetIn p) :
    ∃ g : (I.stp u a i).G c.1, (I.stp u a i).gam c.1 g = 1 ∧ TC.PtOf (x.1 * k (chOf c)) ((I.stp u a i).act c.1 g p).1.1 ∧
      cosetIn ((I.stp u a i).act c.1 g p) = cosetIn p ∧
      ((chi (chOf c) x : ℂˣ) : ℂ) = B.embLL (((I.stp u a i).chr c.1 g : B.LLˣ) : B.LL) := by
  have hd : Disjoint (B.primes X).vGs (I.Q a) :=
    Finset.disjoint_of_subset_right (ColIn.Q_subset_SQ I a) (GlobalTheory.Mem.LevTwist.levOk_twists B X I hI).2.1
  have hy : TC.PtOf (y c * k (chOf c)) ((I.stp u a i).rep c).1.1 :=
    IsPtOf.of_extTo (ColIn.Q_subset_SQ I a) hd (hR.pt c)
  have e : y c * x.1 * k (chOf c) = y c * k (chOf c) * ((k (chOf c))⁻¹ * x.1 * k (chOf c)) := by group
  have e' : x.1 * k (chOf c) = k (chOf c) * ((k (chOf c))⁻¹ * x.1 * k (chOf c)) := by group
  have hu : y c * x.1 * k (chOf c) ∈ UAd B.sp.cm (B.R.N i) := by
    rw [e]
    exact mul_mem hy.uni (mul_mem (mul_mem (inv_mem hp.uni) hx) hp.uni)
  obtain ⟨q, hq⟩ := GlobalTheory.Mem.Col2.RatFrPt.exists_isPtOf_of_rat B.sp.cm ((B.primes X).vT u) (B.primes X).vGs (I.Q a) _ hu fun P hP => by
    refine of_mem_ratAt ?_
    rw [e]
    exact mul_mem (ratAt_of_pt hy hP) (mul_mem (mul_mem (inv_mem (ratAt_of_pt hp hP)) (hr P hP)) (ratAt_of_pt hp hP))
  obtain ⟨g, h1, h2, h3⟩ := (hR.lev c x.1 q hq).1 x.2
  have hq' : TC.PtOf (y c * x.1 * k (chOf c)) ((I.stp u a i).act c.1 g ((I.stp u a i).rep c)).1.1 := h2 ▸ hq
  refine ⟨g, h1, ?_, ?_, hR.chr c x g h1 hq'⟩
  · rw [e, act_eq h1] at hq'
    obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.conds_of_pts hy hq'
    rw [e', act_eq h1]
    exact GlobalTheory.Mem.Col2.TC.ChTw.Match.LocForm.pt_of_conds hp k1 k2 k3 k4 k5
  · rw [← cosetIn_act_congr hI h1 hc, h3, hc]
end GlobalTheory.AdForm.MovedLaw
