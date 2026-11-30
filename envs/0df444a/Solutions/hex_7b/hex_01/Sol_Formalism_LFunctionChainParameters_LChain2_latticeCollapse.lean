-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain2.latticeCollapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:28:57.088957+00:00
-- url     : https://prove2.me/submissions/899dda29-810d-444e-86de-013152544f58

import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_2e.hex_29.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SlopeInequalityOfLattices
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_74.hex_45.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AdmissibleSchurLemma
import Definitions.hex_76.hex_2f.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_OneLeThresholdMulPowers
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_3c.hex_be.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ProjectiveLines
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Theorems.hex_5b.hex_f2.Thm_Formalism_LFunctionChainParameters_LChain2_phi_card_pos
import Theorems.hex_c7.hex_f5.Thm_Formalism_LFunctionChainParameters_LChain2_mu_std
import Theorems.hex_ea.hex_ed.Thm_Formalism_LFunctionChainParameters_LChain2_model_card
import Theorems.hex_71.hex_2b.Thm_Formalism_LFunctionChainParameters_LChain2_coll_lat
import Theorems.hex_82.hex_32.Thm_Formalism_LFunctionChainParameters_LChain2_coll_place
import Theorems.hex_e7.hex_2d.Thm_Formalism_LFunctionChainParameters_LChain2_coll_Ga
import Theorems.hex_19.hex_d7.Thm_Formalism_LFunctionChainParameters_LChain2_coll_Fo
import Theorems.hex_d7.hex_09.Thm_Formalism_LFunctionChainParameters_LChain2_coll_EeJ
import Theorems.hex_af.hex_8f.Thm_Formalism_LFunctionChainParameters_LChain2_coll_IO
import Theorems.hex_71.hex_25.Thm_Formalism_LFunctionChainParameters_LChain2_coll_Rd
import Theorems.hex_1c.hex_9b.Thm_Formalism_LFunctionChainParameters_LChain2_coll_h_le
import Theorems.hex_b7.hex_da.Thm_Formalism_LFunctionChainParameters_LChain2_coll_du
import Theorems.hex_1e.hex_34.Thm_Formalism_LFunctionChainParameters_LChain2_collection_family_slope_gap
import Theorems.hex_69.hex_db.Thm_Formalism_LFunctionChainParameters_LChain2_coll_tr
import Theorems.hex_86.hex_64.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_hsg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
open Formalism.HN
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain2
open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.ProjectiveLineModels (stdLat inclMat)
namespace Formalism.LFunctionChainParameters.LChain2
theorem _root_.solution (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (v0 : InfinitePlace K)
    (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (D : ArithData H) (ell : AddChar (E0 × H) ℂ → ℂ) (N : ℕ)
    (TT T2 : Finset H) (m : ℕ) (a : H → ℝ) (w : H → Fin m → E0 × H → ℝ) (G : Glob) (C : Consts) (cT hs : ℝ)
    (T : H → ℕ)
    (hx : 1 ≤ G.x) (hε : 0 < G.ε) (hk : 1 ≤ G.k) (hLa : 0 ≤ G.La) (hv : 0 < G.v) (hm : 1 ≤ m)
    (hsg20 : G.x ^ (-C.cHH) ≤ 1 / 20)
    (hC : 4 ≤ C.cSl1 ∧ 4 * cT ≤ C.cSl1 ∧ 0 ≤ cT ∧ 0 ≤ C.cE ∧ 0 ≤ C.cH ∧ 0 ≤ C.cCount ∧ 0 ≤ C.cSlope ∧ 0 ≤ C.cLoss)
    (hbar : 1 / 4 ≤ G.delBar ∧ 6 * G.x ^ (-C.cHH) ≤ G.etaBar ∧ 0 ≤ G.eBar ∧ G.eBar ≤ 1 / 4)
    (hTp : ∀ u0, (T u0).Prime) (hT4 : ∀ u0, 4 * (PhiSet (H := H)).card ≤ T u0)
    (hT18 : ∀ u0, 18 * ((PhiSet (H := H)).card : ℝ) / (G.x ^ (-C.cHH)) ^ 2 ≤ (T u0 : ℝ))
    (hsmall : ∀ u0, 4 * ((PhiSet (H := H)).card : ℝ) / (T u0 : ℝ) * bTx G.x G.ε ^ 2
      + dT (PhiSet (H := H)).card (T u0) ≤ 1)
    (hCl : ∀ u0, (∑ j : Fin m, (1 / ((PhiSet (H := H)).card : ℝ)) * ∑ ρ : Fin (PhiSet (H := H)).card,
        Real.log (w u0 j (ePhi ρ) * G.v / Real.pi)) + (m : ℝ) * G.lg
        - C.cCount * (G.La + (m : ℝ) ^ 2 * G.La / G.k) ≤ Real.log (T u0 : ℝ))
    (hCu : ∀ u0, Real.log (T u0 : ℝ) ≤ C.cCount * (m : ℝ) * Real.log (bTx G.x G.ε))
    (hs0 : 0 ≤ hs)
    (hmin : ∀ u0, -hs ≤ muMinDef (Pi.basisFun K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1)
      (ProjectiveLineModels.stdLat K _))
    (hmax : ∀ u0, muMaxDef (Pi.basisFun K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card)
        ⊕ Fin ((T u0 - 1) ^ (PhiSet (H := H)).card - (T u0 - 2) ^ (PhiSet (H := H)).card))) (fun _ => 1)
      (ProjectiveLineModels.stdLat K _) ≤ C.cSlope * (Fintype.card TT : ℝ) * aTx G.x G.ε * G.La)
    (hTop : ∀ u0, hs + ∑ t ∈ TT, ∑ j : Fin m, ASK D N (a t) t (w u0 j) ≤
      (∑ t : TT, ((m : ℝ) * (ph (a t) - a t * (Real.eulerMascheroniConstant + Real.log (Real.pi / G.v) - (ell chC).re))
          - a t * Real.log (T u0 : ℝ)))
        + (m : ℝ) * (∑ t : TT, a t) * G.lg
        + C.cDiv * (Fintype.card TT : ℝ) * aTx G.x G.ε * G.La
        + C.cDiv * (m : ℝ) * ((2 * (Fintype.card H : ℝ)) * m * bTx G.x G.ε * G.x ^ G.ε
            + (T2.card : ℝ) * G.k * bTx G.x G.ε * G.x ^ G.ε
              / ((Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * G.x ^ (-G.ε))))
          * G.x ^ (C.eDiv * G.ε)) :
    ∃ (Mw : ℕ) (Fm : H → Fam (Fin Mw) m), 0 < Mw ∧ (Mw : ℝ) < G.x ^ C.cHH + 1 ∧ (∀ u0 u, (Fm u0).T u = T u0) ∧
      InputsL D ell G C cT N TT T2 a w Fm ∧ LossBounds (mkData G C.cHH D ell N TT T2 a w Fm) C := by
  obtain ⟨hc1, hc2, hcT, hcE, hcH, hcC, hcS, hcL⟩ := hC
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbar
  have hx0 : 0 < G.x := by linarith
  have hk0 : 0 < G.k := by linarith
  have hsg : 0 < G.x ^ (-C.cHH) := Real.rpow_pos_of_pos hx0 _
  have hf : 1 ≤ (PhiSet (H := H)).card := phi_card_pos
  have hb : 0 < bTx G.x G.ε := Real.exp_pos _
  have hb2' : 2 ≤ bTx G.x G.ε := by
    have h1 : 1 ≤ G.x ^ G.ε := Real.one_le_rpow hx hε.le
    have := Real.add_one_le_exp (G.x ^ G.ε)
    unfold bTx
    linarith
  have hT : ∀ u0, 4 ≤ T u0 := fun u0 => by have := hT4 u0; omega
  have hMw : 1 / G.x ^ (-C.cHH) ≤ ((⌈1 / G.x ^ (-C.cHH)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hMw2 : ((⌈1 / G.x ^ (-C.cHH)⌉₊ : ℕ) : ℝ) < G.x ^ C.cHH + 1 := by
    have h1 : 1 / G.x ^ (-C.cHH) = G.x ^ C.cHH := by
      rw [Real.rpow_neg hx0.le, one_div, inv_inv]
    rw [h1]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)
  have hMpos : 0 < ⌈1 / G.x ^ (-C.cHH)⌉₊ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨Mw, hMwdef⟩ : ∃ n : ℕ, n = ⌈1 / G.x ^ (-C.cHH)⌉₊ := ⟨_, rfl⟩
  rw [← hMwdef] at hMw hMw2 hMpos
  obtain ⟨gE, hgE⟩ : ∃ g : ℝ, g = (m : ℝ) * (∑ t : TT, a t) * G.lg := ⟨_, rfl⟩
  obtain ⟨gG, hgG⟩ : ∃ g : H → ℝ, ∀ u0, g u0 = ∑ t ∈ TT, ∑ j : Fin m, ASK D N (a t) t (w u0 j) :=
    ⟨_, fun _ => rfl⟩
  set Fm : H → Fam (Fin Mw) m := fun u0 =>
    collFam K v0 m (PhiSet (H := H)).card (T u0) Mw (hbT K (PhiSet (H := H)).card (T u0)) (gG u0) gE with hFm
  set Dd := mkData (W := fun _ : H => Fin Mw) G C.cHH D ell N TT T2 a w Fm with hDd
  have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnT : (0 : ℝ) ≤ Dd.nT := Nat.cast_nonneg _
  have hnH : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have haa : (0 : ℝ) < Dd.a := mul_pos hx0 hb
  have hxe : 0 < G.x ^ G.ε := Real.rpow_pos_of_pos hx0 _
  have hB0 : 0 < Dd.B0 := by
    show 0 < (2 * (Fintype.card H : ℝ)) * m * bTx G.x G.ε * G.x ^ G.ε
    positivity
  have hbp : 0 < bpTx G.x G.ε := div_pos (mul_pos hx0 hb) (Real.exp_pos _)
  have hXpp : 0 < XppH H G := by
    show 0 < aTx G.x G.ε / (bpTx G.x G.ε / (G.x * (Fintype.card H : ℝ)))
    have h2 : 0 < aTx G.x G.ε := mul_pos hx0 hb
    positivity
  have hne : ∀ u0, Nonempty (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card)) := fun u0 =>
    ⟨⟨0, (model_card _ (T u0) (hT u0)).1⟩⟩
  have hLoP : 0 ≤ Dd.LoP C := by
    show 0 ≤ C.cLoss * Dd.nT * (m : ℝ) * bTx G.x G.ε * G.x ^ (C.eLoss * G.ε)
    have := Real.rpow_pos_of_pos hx0 (C.eLoss * G.ε)
    positivity
  refine ⟨Mw, Fm, hMpos, hMw2, fun _ _ => rfl, ⟨fun u0 => coll_lat K v0 m _ (T u0) Mw _ _ _ _ (hT u0) hsg hsg20 hMw,
    fun u0 => coll_place K v0 m _ (T u0) Mw _ _ _ _ hm hf (hTp u0) (by have := hT u0; omega) (hT4 u0) (hsmall u0),
    ⟨hc1, hc2, fun u0 u => ⟨?_, ?_⟩⟩, hv, fun u0 u => coll_du K v0 m _ (T u0) Mw _ _ _ (hT u0) u, hb4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ cT * (TT.card : ℝ) * (m : ℝ) * (aTx G.x G.ε / G.k + bpTx G.x G.ε)
    have h2 : 0 < aTx G.x G.ε := mul_pos hx0 hb
    positivity
  · have : (Fm u0).Rd u = 0 := coll_Rd K v0 m _ (T u0) Mw _ _ _ u
    rw [this]
    exact mul_nonneg (by linarith) hXpp.le
  ·
    intro u0 u
    have := hne u0
    have e1 : Dd.muCC u0 = 0 := mu_std K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card))
    have e2 : Dd.h u0 u ≤ hs := coll_h_le K v0 m _ (T u0) Mw (gG u0) gE (hT u0) hs hs0 (hmin u0) u
    have e3 : Dd.Fo u0 = gE - gG u0 := coll_Fo K v0 m _ (T u0) Mw _ _ _ hm
    have ht := hTop u0
    rw [← hgG u0, ← hgE] at ht
    rw [e1, e3]
    show 0 + Dd.h u0 u - (gE - gG u0) ≤
      (∑ t : TT, ((m : ℝ) * (ph (a t) - a t * (Real.eulerMascheroniConstant + Real.log (Real.pi / G.v) - (ell chC).re))
          - a t * Real.log (T u0 : ℝ)))
        + C.cDiv * (Fintype.card TT : ℝ) * aTx G.x G.ε * G.La
        + C.cDiv * (m : ℝ) * ((2 * (Fintype.card H : ℝ)) * m * bTx G.x G.ε * G.x ^ G.ε
            + (T2.card : ℝ) * G.k * bTx G.x G.ε * G.x ^ G.ε
              / ((Fintype.card H : ℝ) * ((Fintype.card H : ℝ) * G.x ^ (-G.ε))))
          * G.x ^ (C.eDiv * G.ε)
    linarith
  ·
    intro u0 u
    have e1 : Dd.Ee u0 u = gE := by
      show ∑ j : Fin m, (Fm u0).EeJ u j = gE
      rw [Finset.sum_congr rfl (fun j _ => coll_EeJ K v0 m _ (T u0) Mw _ _ _ hm u j)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have e2 : (m : ℝ) * Dd.sumA * Dd.lg = gE := hgE.symm
    rw [e1, e2, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hcE (by linarith)) hB0.le
  ·
    intro u0 u u'
    have hh : Dd.h u0 u = Dd.h u0 u' := rfl
    have hTw : Dd.T u0 u = Dd.T u0 u' := rfl
    rw [hh, hTw, sub_self, abs_zero]
    exact mul_nonneg hcH (add_nonneg (mul_nonneg (mul_nonneg hnT haa.le) hLa) (mul_nonneg (by linarith) hB0.le))
  ·
    intro u0 u
    refine ⟨hCl u0, hCu u0, fun u' => ?_⟩
    have hTw : Dd.T u0 u = Dd.T u0 u' := rfl
    rw [hTw, sub_self, abs_zero]
    exact mul_nonneg hcC (Real.log_nonneg hk)
  ·
    intro u0 u
    have := hne u0
    have e1 : Dd.muM u0 u = 0 := mu_std K (Fin ((T u0 - 2) ^ (PhiSet (H := H)).card)
        ⊕ Fin ((T u0 - 1) ^ (PhiSet (H := H)).card - (T u0 - 2) ^ (PhiSet (H := H)).card))
    refine ⟨?_, hmax u0⟩
    rw [e1, neg_nonpos]
    have h1 : 0 ≤ 1 + (m : ℝ) / Dd.k := add_nonneg zero_le_one (div_nonneg (by linarith) hk0.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcS hnT) haa.le) hLa) h1
  ·
    intro u0
    exact le_trans (collection_family_slope_gap K v0 m _ (T u0) Mw (gG u0) gE (hT u0) hMpos)
      (mul_nonneg (Real.rpow_nonneg hx0.le _) hb.le)
  ·
    intro u0
    obtain ⟨t1, t2, t3⟩ := coll_tr K v0 m _ (T u0) Mw (hbT K (PhiSet (H := H)).card (T u0)) (gG u0) gE
      (bTx G.x G.ε) (G.x ^ (-C.cHH)) hm hf (hTp u0) (hT4 u0) (by nlinarith) (hsmall u0) hMpos hsg (hT18 u0)
    exact ⟨le_trans t1 hb1, le_trans t2 hb2, le_trans t3 hb3⟩
  ·
    intro u0
    have e1 : Dd.Ga u0 = gG u0 := coll_Ga K v0 m _ (T u0) Mw _ _ _ hm
    have e2 : Dd.ASK u0 = gG u0 := (hgG u0).symm
    have e3 : Dd.IO u0 = 0 := coll_IO K v0 m _ (T u0) Mw _ _ _
    rw [e1, e2, e3, sub_self]
    exact ⟨hLoP, hLoP⟩
end Formalism.LFunctionChainParameters.LChain2
