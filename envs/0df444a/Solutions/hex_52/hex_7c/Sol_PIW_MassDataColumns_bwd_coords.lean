-- Prove2me | solution 1 for PIW.MassDataColumns.bwd_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:30.936489+00:00
-- url     : https://prove2.me/submissions/28a6d5b1-14e1-4b0e-8939-b5b8fd08d3aa

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
import Theorems.hex_44.hex_89.Thm_PIW_MassDataColumns_key_coord
import Theorems.hex_48.hex_f4.Thm_PIW_MassDataColumns_hAv_eq
import Theorems.hex_f8.hex_5d.Thm_PIW_MassDataColumns_hEmb_mulVec_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_c7.Thm_PIW_MassDataColumns_coords_weight_vector
import Theorems.hex_2f.hex_95.Thm_PIW_MassDataColumns_crd_sub
import Theorems.hex_b4.hex_31.Thm_PIW_MassDataColumns_inG_add
import Theorems.hex_21.hex_d6.Thm_PIW_MassDataColumns_inG_sub
import Theorems.hex_13.hex_59.Thm_PIW_MassDataColumns_inG_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hW : WClause X hb u p θ Q) (x : KvH X u p.1) (Bo : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p))
    (hYc : ∀ v, crd X p θ Q ((Ymat X u p x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) =
      hEmb D.R.rS (Bo.map (algebraMap (Op X p) (FpX X p))) *ᵥ crd X p θ Q v) (i : Fin D.R.k)
    (hcol : ∀ j, i ≤ j → InG X p ((Bo j i : FpX X p) - if j = i then 1 else 0)) (s : Idx D.R.rS D.R.k) :
    InG X p (crd X p θ Q ((Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
        (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) s -
      ∑ j ∈ Finset.univ.filter (fun j : Fin D.R.k => j.1 < i.1),
        (Bo j i : FpX X p) * crd X p θ Q ((Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
          PI.FinKW.vecV X.B.I p.1 (X.bw j)) s) := by
  choose c hc using coords_weight_vector X hb u p θ Q hW
  have hY : crd X p θ Q ((Amat X hb u p : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ
      (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) =
      hEmb D.R.rS (Bo.map (algebraMap (Op X p) (FpX X p))) *ᵥ
          (Pi.single (wI i) 1 - ((gOf p : ℕ) : FpX X p) • (fun s => ((c i s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p))) -
        (Pi.single (wI i) 1 - ((gOf p : ℕ) : FpX X p) • (fun s => ((c i s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p))) := by
    rw [hAv_eq, crd_sub, hYc, hc i]
  rw [hY]
  simp_rw [hc]
  have hal : ∀ z : Op X p, algebraMap (Op X p) (FpX X p) z = (z : FpX X p) := fun z => rfl
  set F := Finset.univ.filter (fun j : Fin D.R.k => j.1 < i.1) with hF
  have hG2 : ∀ s' : Idx D.R.rS D.R.k, InG X p (((gOf p : ℕ) : FpX X p) *
      ∑ j ∈ F, (Bo j i : FpX X p) * ((c j s' : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) := fun s' =>
    ⟨∑ j ∈ F, Bo j i * c j s', by push_cast; rfl⟩
  by_cases hs : IsW s
  · obtain ⟨j0, rfl⟩ := hs
    have h1 := key_coord X p θ Q (Bo.map (algebraMap (Op X p) (FpX X p))) i j0 (c i)
    rw [h1]
    have hG1 : InG X p (((gOf p : ℕ) : FpX X p) *
        (∑ j' : Fin D.R.k, (Bo.map (algebraMap (Op X p) (FpX X p))) j0 j' *
          ((c i (wI j') : p.1.adicCompletionIntegers X.B.I.F) : FpX X p) -
          ((c i (wI j0) : p.1.adicCompletionIntegers X.B.I.F) : FpX X p))) :=
      ⟨∑ j' : Fin D.R.k, Bo j0 j' * c i (wI j') - c i (wI j0), by push_cast; rfl⟩
    have hsum : ∑ j ∈ F, (Bo j i : FpX X p) *
        ((Pi.single (wI j) 1 - ((gOf p : ℕ) : FpX X p) •
          (fun s => ((c j s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) : Idx D.R.rS D.R.k → FpX X p)) (wI j0) =
        (if j0 ∈ F then (Bo j0 i : FpX X p) else 0) -
          ((gOf p : ℕ) : FpX X p) * ∑ j ∈ F, (Bo j i : FpX X p) *
            ((c j (wI j0) : p.1.adicCompletionIntegers X.B.I.F) : FpX X p) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq,
        mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    by_cases hij : i ≤ j0
    · have hn : j0 ∉ F := by
        rw [hF, Finset.mem_filter]
        intro h
        exact absurd h.2 (not_lt.2 hij)
      rw [if_neg hn]
      have h3 := inG_add (inG_sub (hcol j0 hij) hG1) (hG2 (wI j0))
      convert h3 using 1
      simp only [Matrix.map_apply, hal]
      ring
    · have hm : j0 ∈ F := by
        rw [hF, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_not_ge hij⟩
      have hne : j0 ≠ i := fun h => hij (h ▸ le_rfl)
      rw [if_pos hm, if_neg hne]
      have h3 := inG_add (inG_sub (inG_zero (X := X) (p := p)) hG1) (hG2 (wI j0))
      convert h3 using 1
      simp only [Matrix.map_apply, hal]
      ring
  · rw [Pi.sub_apply, hEmb_mulVec_frame _ _ s hs, sub_self, zero_sub]
    have hsum : ∑ j ∈ F, (Bo j i : FpX X p) *
        ((Pi.single (wI j) 1 - ((gOf p : ℕ) : FpX X p) •
          (fun s => ((c j s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) : Idx D.R.rS D.R.k → FpX X p)) s =
        -(((gOf p : ℕ) : FpX X p) * ∑ j ∈ F, (Bo j i : FpX X p) *
          ((c j s : p.1.adicCompletionIntegers X.B.I.F) : FpX X p)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj : s ≠ wI j := fun h => hs ⟨j, h⟩
      rw [Pi.sub_apply, Pi.single_eq_of_ne hsj, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, neg_neg]
    exact hG2 s
end PIW.MassDataColumns
