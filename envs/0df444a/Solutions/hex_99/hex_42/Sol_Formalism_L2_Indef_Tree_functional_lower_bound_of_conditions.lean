-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.functional_lower_bound_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:21.215579+00:00
-- url     : https://prove2.me/submissions/22d3a6c1-a02b-4572-94f4-4ea89ae2d0e7

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_09.hex_29.Thm_Formalism_L2_Indef_Tree_htLe_mono
import Theorems.hex_7a.hex_2a.Thm_Formalism_L2_Indef_Tree_size_le
import Theorems.hex_fa.hex_23.Thm_Formalism_L2_Indef_Tree_localization_mono
import Theorems.hex_cf.hex_e5.Thm_Formalism_L2_Indef_Tree_idealSmul_one_le
import Theorems.hex_89.hex_20.Thm_Formalism_L2_Indef_Tree_hence_local
import Theorems.hex_37.hex_2d.Thm_Formalism_L2_Indef_Tree_ip_first
import Theorems.hex_85.hex_8f.Thm_Formalism_L2_Indef_Tree_psi_inj
import Theorems.hex_2b.hex_12.Thm_P2M_Formalism_L2_Indef_Tree_vw_one__c44926f796ba
import Theorems.hex_df.hex_3a.Thm_Formalism_AtG_height_h0_index_bound
import Theorems.hex_43.hex_d3.Thm_Formalism_AtG_norm_height_bound
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_c4.hex_6d.Thm_P2M_PI_local_global_inclusion__f567540d67ab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.Indef.Tree
theorem _root_.solution [IsTotallyComplex K] (wf : Df.WF) (S : IndefData Df) (N : IndefNum Bs) (O : FunData K Df)
    (C x CH b : ℝ)
    (hD : 0 < S.D) (hH0 : S.H0) (hl1a : S.BaseTypeSubspacesMapOntoBothSides) (hl1c : S.RowLatticeBoundForBasis) (hXE : ∀ v, IsUnit (S.XE v).det)
    (hRR : Submodule.IsLattice K S.RR)
    (hRRw : ∀ w : Pl K, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal S.RR =
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat (S.ι (S.μ w)) (Df.abelian₂ (S.μ w))))
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hL1 : 1 ≤ Real.log b) (hLx : Real.log b + Real.log x ≤ 3 * Real.log b)
    (hhh : N.hh = x ^ CH * b)
    (hMM : LeafMM O C) (hCc : LeafC S O) (hKer : LeafKer O) (hFP : LeafFP O S.μ C b) (hIP : LeafIP S O C b)
    (hSq : LeafOneSquare O S.μ C b) (hN0 : PrimeCountingSumBound O C x b) (hINT : LeafINT O C b) (hARCH : LeafARCH O C b)
    (hTHB : LeafTHB O C x b) (hH1 : leafHypothesesConst O) (hH7 : LatticeConstantBound O b) (hB5 : DegreeAndSizeBounds O C b) (hB7 : PrimePowerModuliSumBound O C b)
    (hCS : LeafCS O b) (hWt : LeafWt O C b) (hPol : LeafPol O C x CH b) :
    S.FUN N := by
  classical
  obtain ⟨hMfg, hM0, hX', hEM⟩ := hMM
  obtain ⟨Ψ, hΨ⟩ := hCc
  obtain ⟨hFPa, hFPs, hBF⟩ := hFP
  obtain ⟨hIPa, g, hg, hgm⟩ := hIP
  obtain ⟨hr0, hrr, hSe, hdd, hdN, hyy, hcc, hsq⟩ := hSq
  obtain ⟨hSd, hN0s⟩ := hN0
  obtain ⟨hdl, hBδ, hz⟩ := hINT
  obtain ⟨-, hT, hTd⟩ := hTHB
  have hκ : ∀ v, 0 < S.κ v := hl1c.2.2.1
  have hμ0 : ∏ ij, O.rq Bs.μ0 ij = 1 := Finset.prod_eq_one fun ij _ => hr0 ij
  have hc0 : Ψ * S.ι Bs.μ0 * Df.Pq Bs.μ0 = O.vmu Bs.μ0 := by
    have := hΨ Bs.μ0 (Or.inl rfl); rwa [hμ0, inv_one, one_smul] at this
  have hInj : Function.Injective Ψ.mulVec :=
    psi_inj S O Ψ hc0 hKer (hl1c.1 Bs.μ0) (wf.Pq_surj Bs.μ0)

  have hrne : ∀ w : Pl K, (∏ ij, O.rq (S.μ w) ij) ≠ 0 := fun w => Finset.prod_ne_zero_iff.mpr fun ij _ => hrr w ij
  set T : Finset (Pl K) := S.Tw ∪ O.Tf with hTdef
  set a : Pl K → ℤ := fun w => vw w (∏ ij, O.rq (S.μ w) ij) + O.dF w with hadef
  have hloc : ∀ w : Pl K, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (S.RR.map ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K))) ≤
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-(a w)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) O.M) := fun w =>
    hence_local w S.RR (S.ι (S.μ w)) (Df.Pq (S.μ w)) (Df.Mt (S.μ w)) Ψ (O.vmu (S.μ w)) O.M _ (hrne w) (O.dF w)
      (hRRw w) (hΨ _ (Or.inr ⟨w, rfl⟩)) (hFPa w)
  have ha0 : ∀ w : Pl K, w ∉ T → a w = 0 := by
    intro w hw
    have hw1 : w ∉ S.Tw := fun h => hw (Finset.mem_union_left _ h)
    have hw2 : w ∉ O.Tf := fun h => hw (Finset.mem_union_right _ h)
    have hμ : S.μ w = Bs.μ0 := by
      by_contra h; exact hw1 ((hH0.2 w).mpr h)
    simp only [hadef, hμ, hμ0, vw_one', hFPs w hw2, add_zero]
  have hincl := PI.local_global_inclusion' K (Fin O.n → K) (S.RR.map ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K))) O.M
    T a (fun w _ => hloc w) (fun w hw => by
      refine le_trans (hloc w) (localization_mono _ ?_)
      rw [ha0 w hw, neg_zero, zpow_zero]
      exact idealSmul_one_le O.M)

  have hInf : htMap (Pi.basisFun K (Fin S.D)) (Formalism.DivisionValues.scaleFrame (fun v => (S.κ v)⁻¹) S.XE)
      (Pi.basisFun K (Fin O.n)) O.X' (Matrix.mulVecLin Ψ) ≤ O.bIP C b := by
    have h1 := ip_first wf S hl1a hl1c hXE hD O.X' hX' Ψ hInj g hg
    have h2 := hIPa (Ψ * S.ι Bs.μ0) hc0
    unfold FunData.bIP
    linarith

  have hBF' : ∑ w ∈ T, lw w * (O.dF w : ℝ) ≤ O.bFP C b / 2 := by
    have e : ∑ w ∈ T, lw w * (O.dF w : ℝ) = ∑ w ∈ O.Tf, lw w * (O.dF w : ℝ) := by
      refine (Finset.sum_subset Finset.subset_union_right fun w _ hw => ?_).symm
      rw [hFPs w hw]; simp
    rw [e]; linarith

  set BB := max (O.bArch C b + 6 * O.bDel C b) (O.bTH C x b) with hBB
  have hnorm : ∀ ij, HtLe (fun _ => 0) (O.zA ij) BB ∧ HtLe (fun _ => 0) (O.zA' ij) BB := by
    intro ij
    obtain ⟨h0, h0', hv⟩ := hz ij
    obtain ⟨hA, hA'⟩ := hARCH ij
    refine ⟨htLe_mono (Formalism.AtG.norm_height_bound K (O.zA ij) O.dl (O.bDel C b) h0 hdl (fun w => (hv w).1) hBδ) ?_,
      htLe_mono (Formalism.AtG.norm_height_bound K (O.zA' ij) O.dl (O.bDel C b) h0' hdl (fun w => (hv w).2) hBδ) ?_⟩
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  have hb0 : 0 ≤ b := by
    obtain ⟨hmfN, -⟩ := hB5
    have : (0 : ℝ) ≤ (O.m : ℝ) * O.f * (O.N : ℝ) ^ 2 := by positivity
    linarith
  have hBN0 : 0 ≤ O.bTH C x b := by
    unfold FunData.bTH
    have : 0 ≤ Real.log b + Real.log x := by linarith [Real.log_nonneg hx]
    have : (0 : ℝ) ≤ C := by linarith
    positivity
  have h := Formalism.AtG.height_h0_index_bound K (Fin O.n → K) (Fin O.n) S.D hD S.XE S.κ (Pi.basisFun K (Fin O.n)) O.X' hXE hκ hX'
    S.RR O.M (Matrix.mulVecLin Ψ) T a (fun w => (O.dF w : ℝ)) (O.EMM C) (O.bIP C b) (O.bFP C b / 2) (x ^ CH) b
    hRR hMfg hM0 (fun x y hxy => hInj hxy) hincl hEM hInf hBF' O.Sq O.m O.N O.dl O.Sd O.Se O.N0
    (fun w => O.rq (S.μ w)) O.zA O.zA' O.zT O.zTd O.gT O.ch O.dd O.hd O.yy O.S0 O.cc (O.ee C b) O.qq BB (O.bTH C x b)
    (O.bDel C b) (fun w _ => by simp [hadef]) hdl hSd (fun ij s h1 h2 => (hN0s ij s h1 h2).1) hSe hrr hdd hdN
    (fun ij => by have := hyy ij; omega) hcc (fun w _ ij => hsq w ij) hnorm
    (fun ij s => htLe_mono (hT ij s) (le_max_right _ _)) (fun ij c s => htLe_mono (hTd ij c s) (le_max_right _ _))
    hBN0 (fun ij s h1 h2 => (hN0s ij s h1 h2).2) hBδ (size_le O C x CH b hC hx hL1 hLx hH1 hB5 hB7 hCS hWt hPol)
  show S.muMaxRR ≤ N.hh - meanLog S.κ
  rw [hhh]
  unfold IndefData.muMaxRR
  linarith
end Formalism.L2.Indef.Tree
