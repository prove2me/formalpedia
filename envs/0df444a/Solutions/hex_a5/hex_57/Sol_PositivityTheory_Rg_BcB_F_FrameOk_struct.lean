-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FrameOk.struct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:25:32.257902+00:00
-- url     : https://prove2.me/submissions/dbbccc1d-f538-43b3-80ac-23a6202cdf27

import Definitions.hex_f2.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_FrameBound
import Definitions.hex_2a.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PStruct
import Definitions.hex_e5.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFrameOk
import Theorems.hex_06.hex_53.Thm_PositivityTheory_Rg_BcB_F_FrameOk_wirtinger_sub
import Theorems.hex_1a.hex_ca.Thm_PositivityTheory_Rg_BcB_F_FrameOk_gen_cases
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_CptSobProof_Van_rw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ed.hex_c5.Thm_PositivityTheory_Rg_BcB_F_FrameOk_comm_beta
import Theorems.hex_b6.hex_0c.Thm_PositivityTheory_Rg_BcB_F_FrameOk_comm_gen
import Theorems.hex_a2.hex_03.Thm_PositivityTheory_Rg_BcB_F_FrameOk_oks
import Theorems.hex_59.hex_15.Thm_PositivityTheory_Rg_BcB_F_LocOk_wirtinger_sub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.FrameOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ} {hR : Rd.ReadLimit} {π : Submodule ℂ (UA E n → ℂ)} {S T : Finset (Pl E)} {F₀ : Frame0 hR π S}
  (F : RunFrame F₀ T)
namespace PositivityTheory.Rg.BcB.F.FrameOk
theorem _root_.solution : F.Struct := by
  have hS := F₀.hSec
  have hP := wirtinger_sub F
  have hd := F.ok
  have okPT : ∀ i (L : LM F.d.kap (F₀.C.a i) (n - F₀.C.a i)) wa wb, F.d.IsGen _ (F₀.C.le i) L →
      ((F₀.A i).pt wa wb (F.ψ i L) (PositivityTheory.Rg.BcB.F.sizeOf (F.ψ i L))).Ok :=
    fun i L wa wb hL => (oks (A := F₀.A i) hd hS hP (F₀.C.le i) wa wb).1 L hL
  have stE : ∀ i (t : PT (F.B i)), star t.op = ContinuousLinearMap.adjoint t.op :=
    fun _ _ => ContinuousLinearMap.star_eq_adjoint _
  have opS : ∀ i (c : ℂ), BGen.op (Sum.inl c : BGen (F.B i)) = c • (1 : (F.B i).Hb →L[ℂ] (F.B i).Hb) := fun _ _ => rfl
  refine ⟨fun x i => ?_, fun i => (oks (A := F₀.A i) hd hS hP (F₀.C.le i) _ _).2.1,
    fun i => ⟨(oks (A := F₀.A i) hd hS hP (F₀.C.le i) _ _).2.2.1,
      (oks (A := F₀.A i) hd hS hP (F₀.C.le i) _ _).2.2.2 _ _⟩, fun x y i => ?_, fun x y i => ?_, fun i x => ?_⟩
  · rcases gen_cases F x i with ⟨c, hc⟩ | ⟨L, wa, wb, hL, hx⟩
    · rw [hc]; exact trivial
    · rw [hx]; exact okPT i L wa wb hL
  · rcases gen_cases F x i with ⟨c, hc⟩ | ⟨L, wa, wb, hL, hx⟩
    · rw [hc, opS]; exact (Commute.one_left _).smul_left c
    rcases gen_cases F y i with ⟨c', hc'⟩ | ⟨L', wa', wb', hL', hy⟩
    · rw [hc', opS]; exact (Commute.one_right _).smul_right c'
    rw [hx, hy]
    exact (comm_gen (A := F₀.A i) hd hS hP (F₀.C.le i) hL hL' wa wb wa' wb').1
  · rcases gen_cases F x i with ⟨c, hc⟩ | ⟨L, wa, wb, hL, hx⟩
    · rw [hc, opS]; exact (Commute.one_left _).smul_left c
    rcases gen_cases F y i with ⟨c', hc'⟩ | ⟨L', wa', wb', hL', hy⟩
    · rw [hc', opS, star_smul, star_one]; exact (Commute.one_right _).smul_right _
    rw [hx, hy]
    show Commute (PT.op (B := F.B i) _) (star (PT.op (B := F.B i) _))
    rw [stE]
    exact (comm_gen (A := F₀.A i) hd hS hP (F₀.C.le i) hL hL' wa wb wa' wb').2
  · rcases gen_cases F x i with ⟨c, hc⟩ | ⟨L, wa, wb, hL, hx⟩
    · rw [hc, opS, star_smul, star_one]
      exact ⟨(Commute.one_right _).smul_right c, (Commute.one_right _).smul_right _⟩
    rw [hx]
    have h := comm_beta (A := F₀.A i) hd hS hP (F₀.C.le i) hL (fun _ => []) (fun _ => []) wa wb
    refine ⟨h.1, ?_⟩
    show Commute (PT.op (B := F.B i) _) (star (PT.op (B := F.B i) _))
    rw [stE]
    exact h.2
end PositivityTheory.Rg.BcB.F.FrameOk
