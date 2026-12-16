-- Prove2me | solution 1 for GlobalTheory.Transport.Pen.psiAt_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:09.283622+00:00
-- url     : https://prove2.me/submissions/dca90134-c03a-424e-867f-6f9d9efb3bf0

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Theorems.hex_28.hex_a0.Thm_GlobalTheory_Transport_Pen_lift_cong
import Theorems.hex_d0.hex_f4.Thm_GlobalTheory_Transport_Pen_good_eq
import Theorems.hex_d9.hex_72.Thm_GlobalTheory_Transport_Pen_frames_cong
import Theorems.hex_bc.hex_63.Thm_GlobalTheory_Transport_Pen_psiAt_cosetIn
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2c.hex_ea.Thm_GlobalTheory_LastSteps_good_PsiAt
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_dc.hex_1a.Thm_GlobalTheory_TopStep_qOf_notMem_sq
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_56.hex_e0.Thm_PI_QnHermHaar_repY
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Pen
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.Transport.Pen
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hL : L.Ok Ch sel mu cst G m2) (al : L.β m2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    {u : Pr.Word} {F : Type} [Field F] [NumberField F] [Algebra F X.E] {hc : CMData F X.E}
    (p q : PtAt R sel mu cst u m2) (p' q' : PtAt R sel mu cst u (m2 + 1)) {k y : GL (Fin (R.N m2)) (AfE F X.E)}
    {k' y' : GL (Fin (R.N (m2 + 1))) (AfE F X.E)} (hp : IsPtOf hc k p.1.1) (hN : p.1.1.deco.1.N = stdLat X.E _)
    (hp' : IsPtOf hc k' p'.1.1) (hN' : p'.1.1.deco.1.N = stdLat X.E _) (hq : IsPtOf hc (y * k) q.1.1)
    (hq' : IsPtOf hc (y' * k') q'.1.1) (h : cosetIn q' = cosetIn p') {x x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))}
    (hx : Lt Valued.v (ColAd.locM P.1 y'⁻¹ * homM P.1 x * ColAd.locM P.1 y - homM P.1 x₀)) :
    PsiAt Ch sel mu cst m2 P (L.h m2 al P) (inFr (frsF sel mu p.1.1 P) (frsF sel mu p'.1.1 P) x₀)
        ((frsF sel mu p'.1.1 P).symm (repY p'.1.2)) =
      PsiAt Ch sel mu cst m2 P (L.h m2 al P) (inFr (frsF sel mu q.1.1 P) (frsF sel mu q'.1.1 P) x)
        ((frsF sel mu q'.1.1 P).symm (repY q'.1.2)) := by
  rw [psiAt_cosetIn hL al P hP p' q' h]
  have hlift : ∀ {j : ℕ} (r : ChPt (R := R) sel mu u j), IsLiftFr r.deco.1 ⟨P.1, hP⟩ (frsF sel mu r P) := fun r => by
    unfold frsF
    rw [dif_pos hP]
    exact liftFr_spec r.deco.2 _
  have key := frames_cong (P := P.1) (k := k) (y := y) (k' := k') (y' := y')
    (f := frsF sel mu p.1.1 P) (g := frsF sel mu q.1.1 P) (f' := frsF sel mu p'.1.1 P) (g' := frsF sel mu q'.1.1 P)
    (fun z => by have := (hlift p.1.1).1 z; rwa [Deco.at, hN] at this)
    (fun z => by have := (hlift p'.1.1).1 z; rwa [Deco.at, hN'] at this)
    (lift_cong hp ⟨P.1, hP⟩ (hlift p.1.1)) (lift_cong hp' ⟨P.1, hP⟩ (hlift p'.1.1)) (lift_cong hq ⟨P.1, hP⟩ (hlift q.1.1))
    (lift_cong hq' ⟨P.1, hP⟩ (hlift q'.1.1)) hx
  have h1 := good_eq (qOf_notMem_sq hX hPr hP) (GlobalTheory.LastSteps.good_PsiAt Ch sel mu cst hL.hm P hP (hL.stabG m2 al P hP)
    ((frsF sel mu q'.1.1 P).symm (repY q'.1.2))) key.1 key.2
  exact h1
end GlobalTheory.Transport.Pen
