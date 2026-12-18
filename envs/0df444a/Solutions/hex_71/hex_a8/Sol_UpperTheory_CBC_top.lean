-- Prove2me | solution 1 for UpperTheory.CBC.top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T10:44:02.557995+00:00
-- url     : https://prove2.me/submissions/3f772660-0975-4f2a-b54c-8e2ae6c1ded9

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_8a.hex_42.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_ConjIsoOf
import Theorems.hex_32.hex_51.Thm_UpperTheory_CBC_conjIso_of
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_12.hex_f0.Thm_Formalism_L2_SG_Pf_LatEx_hconj
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_34.hex_d7.Thm_Formalism_MainNotions_WeightDegreeSizes_h11
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_52.hex_71.Thm_GlobalTheory_LengthCommensurable_inf
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_ProjModelDim_IsHolFamily_eventually
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_RelExp_HolAt_eventually
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6f.hex_a2.Thm_P2M_PI_LocMassTypW_SD_sat__ba17da1f202c
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_a3.hex_df.Thm_PI_TCS_Tr_inf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory UpperTheory.CBC
namespace UpperTheory.CBC
theorem _root_.solution (hN : GlobalTheory.Mem.LiteralAutomorphy.LitN) (smo : StrongMultOneReal) (h1 : SCuspOf) (h2 : SIsCusp) (h3 : SIsoSat) (h4 : STwSat)
    (h5 : SSatEx) (h6 : SSatUniq) (h7 : SSmo) (h8 : SConjSpaceC) (h9 : SConjSpaceR) (h10 : SConjSatC) (h11 : SConjSatR)
    (h12 : SNormPow) : LitCBC → CyclicBaseChange := by
  intro L K M _ _ _ _ _ _ hp hK hM n hn
  obtain ⟨L1, L2, L3⟩ := L K M hp hK hM n hn
  refine ⟨?_, ?_, ?_⟩
  · intro sat inf hc
    obtain ⟨π, rfl, rfl⟩ := h1 K n sat inf hc
    rcases L1 π with ⟨η, hη, hi⟩ | ⟨P, hw, hinf⟩
    · refine Or.inl ⟨η, hη, ?_⟩
      filter_upwards [h4 K n π η, h5 K n π] with v ⟨hu, ht⟩ ⟨B, hB⟩
      exact ⟨hu, B, hB, h6 K n π v _ _ (h3 K n _ _ hi v _ (ht B hB)) hB⟩
    · exact Or.inr ⟨P.sat, P.inf, h2 M n P, hw, hinf⟩
  · intro sat' inf' hc' hinv
    obtain ⟨P, rfl, rfl⟩ := h1 M n sat' inf' hc'
    refine (fun ⟨π, hw, hinf⟩ => ⟨π.sat, π.inf, h2 K n π, hw, hinf⟩) (L2 P fun σ => ?_)
    refine conjIso_of hN smo h7 h8 h9 h10 h11 hn P σ fun g _ hund _ => ?_
    filter_upwards [hinv] with w hall
    exact hall (g w) (hund w)
  · intro sat inf sat' inf' hc hc' hw
    obtain ⟨π, rfl, rfl⟩ := h1 K n sat inf hc
    obtain ⟨P, rfl, rfl⟩ := h1 M n sat' inf' hc'
    have hconj : ∀ σ : M ≃ₐ[K] M, P.ConjIso σ.toRingEquiv := fun σ => by
      refine conjIso_of hN smo h7 h8 h9 h10 h11 hn P σ fun g hinj hund hnorm => ?_
      filter_upwards [hw, hinj.tendsto_cofinite.eventually hw] with w h1' h2'
      obtain ⟨f, hf⟩ := h12 K M w
      obtain ⟨B, hB, hPB⟩ := h1' f hf
      obtain ⟨B', hB', hPB'⟩ := h2' f (by rw [hnorm w, hund w]; exact hf)
      rw [hund w] at hB'
      obtain rfl := h6 K n π _ _ _ hB hB'
      exact ⟨_, hPB, hPB'⟩
    obtain ⟨La, Lb⟩ := L3 π P hconj hw
    refine ⟨fun η hη ht => La η hη (h7 hN smo K n hn _ _ ?_), fun sat₁ inf₁ hc₁ hw₁ => ?_⟩
    · filter_upwards [ht, h4 K n π η] with v ⟨_, B, hB, he⟩ ⟨_, htw⟩
      exact ⟨B, he ▸ htw B hB, hB⟩
    · obtain ⟨π₁, rfl, rfl⟩ := h1 K n sat₁ inf₁ hc₁
      obtain ⟨η, hη, hi⟩ := Lb π₁ hw₁
      refine ⟨η, hη, ?_⟩
      filter_upwards [h4 K n π η, h5 K n π] with v ⟨hu, ht⟩ ⟨B, hB⟩
      exact ⟨hu, B, hB, h3 K n _ _ hi v _ (ht B hB)⟩
end UpperTheory.CBC
