-- Prove2me | solution 1 for GlobalTheory.TwU.WildChar.twist_empty_of_tieMoved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:38.33723+00:00
-- url     : https://prove2.me/submissions/1f1c266a-0745-45a2-8b97-5ac9f2e2967e

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_07.hex_31.Thm_GlobalTheory_TwU_WildChar_exists_wild
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_TwU_WildChar_modulus_ne
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_TwU_WildChar_chi_central
import Theorems.hex_1b.hex_e6.Thm_GlobalTheory_TwU_WildChar_move_twist_central
import Theorems.hex_96.hex_65.Thm_GlobalTheory_TwU_WildChar_readsK_twist
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_idx0
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.WildChar
open _root_.Formalism.L2.Col _root_.Formalism.L2.DIV _root_.Formalism.L2.Ker _root_.Formalism.UG _root_.Formalism.L2.Forms
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
namespace GlobalTheory.TwU.WildChar
theorem _root_.solution (h : TieOnAllReadings) {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
    (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (Kc : G.Consts) (Y : DivX (I.rec7 l Z))
    (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Y cX) (t : KerEntTied ex) (dt : Formalism.L2.Herm.unitaryOneFiniteAdeles (I.rec7 l Z).sp.cm →* (I.rec7 l Z).Dt)
    (hS : StdData I l Z t dt) (u : B.Word) (a : I.ι) (bad Ch chOf eY K) (hs : SideNoChar I l Z u a bad Ch chOf eY K)
    (hK : ∀ i hi, I.ReadsK l Z u a i hi (chOf i hi) (K i hi)) : I.Q a = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun P hPQ => ?_
  have h0 : 0 < B.R.m := by have := B.R.two_le_m; omega
  have hN : 0 < B.R.N 0 := by have := B.R.m_add_three_le_k; unfold Ranks.N; omega
  have hsp : conjPrime₂ P ≠ P := fun e => by
    have hm : P ∈ uSG (B.primes X).vGs I.SQ := Finset.mem_union_right _ (I.Q_subset_SQ a hPQ)
    exact (GlobalTheory.Mem.LevTwist.levOk_twists B X I hI).1.split P hm (by rw [e]; exact hm)
  have hu : ∀ w : HeightOneSpectrum (𝓞 B.host.E), conjPrime₂ w = P → w.under (𝓞 B.host.F) = P.under (𝓞 B.host.F) := fun w e =>
    ((under_eq_iff B.host w P).2 (Or.inr e.symm)).symm
  obtain ⟨s, η, s1, s2, s3, hη, hne⟩ := exists_wild (F := B.host.F) (E := B.host.E) B.sp.cm P hsp hu (B.R.N 0) hN (modulus t a) (modulus_ne t a)
  obtain ⟨β⟩ : Nonempty (Ch 0 h0.le) := by
    haveI : NeZero (B.R.N 0) := ⟨hN.ne'⟩
    refine ⟨chOf 0 h0.le ((I.stp u a 0).cl (l.idx0 a).some ⟨(DecoF.base _ _ _ _ _, ∅), ?_⟩)⟩
    rw [ysAt_ys_of_ne I.sel (I.tup a) (I.cst a) (by have := B.R.two_le_m; omega)]
    rfl
  have key : ∀ η' : (P.adicCompletion B.host.E)ˣ →* ℂˣ,
      (∀ y : (P.adicCompletion B.host.E)ˣ, (∃ e : B.host.E, (y : P.adicCompletion B.host.E) = algebraMap B.host.E _ e) → η' y = 1) →
      ∃ hm : Matrix.GeneralLinearGroup.scalar (Fin (B.R.N 0)) s ∈ (K 0 h0.le β).lev.U,
        (K 0 h0.le β).lev.chi ⟨_, hm⟩ * η' (Units.map (adAt B.host.F P).toMonoidHom (s ^ B.R.N 0)) = 1 := fun η' hη' => by
    obtain ⟨k, A, -, H⟩ := h I hI hP l Z L hT Gi Gl Kc Y cX ex t dt hS u a (insert (P.under (𝓞 B.host.F)) bad) Ch chOf eY
      (fun i hi β => twistChart (D := I.rec7 l Z) (K i hi β) P η')
      ⟨fun v hv => hv.elim (fun e => Or.inr ⟨P, hPQ, e.symm⟩) (hs.1 v), fun i hi => ⟨(hs.2 i hi).1, (hs.2 i hi).2⟩⟩
      (fun i hi => readsK_twist I l Z u a i hi (chOf i hi) (K i hi) hPQ hη' (hK i hi))
    obtain ⟨hm, e⟩ := chi_central H h0 β (P.under (𝓞 B.host.F)) (Set.mem_insert _ _) s s1 s2 s3
    exact move_twist_central (K 0 h0.le β).lev P η' (k 0 h0.le β) s hm e
  obtain ⟨m1, e1⟩ := key 1 fun _ _ => rfl
  obtain ⟨m2, e2⟩ := key η hη
  rw [MonoidHom.one_apply, mul_one] at e1
  exact hne (by rwa [e1, one_mul] at e2)
end GlobalTheory.TwU.WildChar
