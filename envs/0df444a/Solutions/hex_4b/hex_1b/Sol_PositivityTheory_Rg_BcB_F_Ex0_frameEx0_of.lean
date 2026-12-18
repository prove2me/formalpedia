-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Ex0.frameEx0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:22:13.104421+00:00
-- url     : https://prove2.me/submissions/003e8892-da9a-4be4-881f-4064dda74853

import Definitions.hex_f2.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_FrameBound
import Definitions.hex_0f.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalExistenceOfUnramified
import Definitions.hex_09.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_AllLeavesMono
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_StFull
import Definitions.hex_46.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameEx0Of
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_77.Thm_GlobalTheory_UniIndexPrime_closure_eq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_e8.hex_6e.Thm_PositivityTheory_Rg_BcB_F_Ex0_local_existence_of_unramified
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Ex0
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Ex0
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.F.Ex0
theorem _root_.solution (hW : WeightEx) (hun : Rig.UnrAE) (hMu : MuEx) (hSec : SecEx) (hU : UnifEx) (hLev : LevelEx) (hS : SplitEx)
    (hB : BadEx2) (hK : KEx) (hT : TranslEx) (hC : ChainEx) (hA : ArchEx) (hWx : F0.WEx) : FrameEx0 := by
  intro hR E _ _ _ hE n hn π hπ S hS1
  choose lam hlam using fun v : InfinitePlace E => hW E n π hπ v.embedding
  obtain ⟨μ, e, hμ, hin, hae, hop⟩ := hMu E hE
  obtain ⟨Sec, d, h⟩ := local_existence_of_unramified hSec hU hLev hS hB hE π hπ (hun E n π hπ) S hS1 μ hin hae hop
  choose u hu using hT E
  obtain ⟨C⟩ := hC E hE n hn μ e hμ lam
  have A := fun i : C.ι => (hA E hE (C.a i) (n - C.a i) (C.l₁ i) (C.l₂ i) _ _ _ _ (C.hG (C.a i)) (C.hG (n - C.a i))
    (C.hC (C.a i)) (C.hC (n - C.a i))).some
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := hK E n Sec h.hSec (d.S₀ ∪ d.Bad)
    (fun w hw => (Finset.mem_union.1 hw).elim (fun a => (h.S₀ w a).1) fun a => (h.bad w a).1) (fun w => μ.loc w) hop d.L h.ok₀.L
  obtain ⟨W, w1, w2⟩ := hWx hR E n μ e lam C A
  have hk : ∀ w : Pl E, ∃ k : ℕ, w ∈ d.Bad → ¬ IsSplitAt w → 1 ≤ k ∧ (∀ γ : UL n w, γ ∈ d.KB w ↔ γ.1 ∈ MB.congK n w k) ∧
      ∀ a ≤ n, d.fix a w = fun y => (((d.KB w).relIndex (KL n w) : ℕ) : ℂ) * MB.pairIndicatorMatch n a (n - a) w k y := fun w => by
    by_cases hw : w ∈ d.Bad ∧ ¬ IsSplitAt w
    · obtain ⟨k, a1, -, a2, a3⟩ := h.mok₀.badI w hw.1 hw.2
      exact ⟨k, fun _ _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hw⟩
  choose kB hkB using hk
  refine ⟨{ lam := lam, hlam := hlam, μ := μ, e := e, hμ := hμ, Sec := Sec, hSec := h.hSec, d₀ := d, ok₀ := h.ok₀, T₀ := h.T₀
            μloc := h.μloc, unif := h.unif, S₀ := h.S₀, S_le := h.S_le, bad := h.bad, good := h.good, kB := kB
            kB_pos := fun w a b => (hkB w a b).1, KBs := d.KB, KBs_lev := fun w a b => (h.mok₀.badS w a b).1
            KB_def := fun w => ?_, fix_def := fun a ha w => ?_, K'_lev := fun w a => (h.mok₀.S w a).2.2
            levFam := h.levFam, level := h.level, fix := h.fix, u₁ := fun a => u a, u₂ := fun a => u (n - a)
            hu := fun a => ⟨hu a, hu (n - a)⟩, C := C, A := A, K := K, hK := k1, Kc := k2, K_good := k3, K_bad := k4
            K_conj := k5, W := W, hW := w1, W_join := w2 }⟩
  · split_ifs with a b
    · rfl
    · have : {γ : UL n w | γ.1 ∈ MB.congK n w (kB w)} = (d.KB w : Set (UL n w)) := Set.ext fun γ => ((hkB w a b).2.1 γ).symm
      rw [this, Subgroup.closure_eq]
    · exact (h.off w a).1
  · split_ifs with b c
    · exact (h.mok₀.badS w b c).2 a ha
    · exact (hkB w b c).2.2 a ha
    · exact (h.off w b).2 a
end PositivityTheory.Rg.BcB.F.Ex0
