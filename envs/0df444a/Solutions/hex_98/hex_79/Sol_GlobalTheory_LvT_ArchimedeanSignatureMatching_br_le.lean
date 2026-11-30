-- Prove2me | solution 1 for GlobalTheory.LvT.ArchimedeanSignatureMatching.br_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:15:18.233959+00:00
-- url     : https://prove2.me/submissions/900a6143-3f64-4aa8-b4b4-6dfd55547a98

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_52.Thm_Formalism_MainNotions_product_first_zeroth_parts_blk_ten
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


section
noncomputable section
namespace GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
private lemma normFock_self_re_nonneg' {n : ℕ} (l : DomWeight n) (f : MvPolynomial (Fin n × Fin n) ℂ) :
    0 ≤ (normFock l f f).re := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [normFock, Formalism.REAL.fockF]
  · exact (normFock_self_pos l hf).le
example (P : Pend X) (w) (c) (φ) (hφ : φ ∈ X.fm.Fi D.R.m) (f) (hf : P.coM w c (φ (X.fm.til c)) = ten f) :
    P.coP w (Pt X φ) c = ten fun τ => P.br τ (f τ) := by
  rw [P.Pt_eq w φ hφ c, hf, Formalism.MainNotions.product_first_zeroth_parts.blk_ten]
example (P : Pend X) (τ : D.what₂.Tau) (h : P.br τ = 0) : ¬ ArchimedeanSignatureMatching P := fun H => by
  obtain ⟨f, -, hf⟩ := (H τ).2.2.1
  exact hf (by rw [h]; rfl)
example (τ : D.what₂.Tau) (h : X.fm.beOn τ = 0) : ¬ ∃ P : Pend X, ArchimedeanSignatureMatching P := fun ⟨_, H⟩ => (H.beOn_pos τ).ne' h
example (P : Pend X) (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau) (f) (hf : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ)) :
    ((sqrtT X : ℂˣ) : ℂ) ^ 2 = X.A.T ∧
    P.br τ (sqAct ℂ _ (lamTr X τ) (Formalism.MainNotions.PrimeDegreeVariant.lastGL ℂ _ (sqrtT X)) f) =
      ((sqrtT X ^ X.fm.deg τ : ℂˣ) : ℂ) • P.br τ f := by
  refine ⟨?_, ?_⟩
  · show ((Real.sqrt (X.A.T : ℝ) : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  · rw [← degZ_tr]
    exact (h τ).2.2.2.2.1 _ f (by rw [delSq_lamTr]; exact hf)
end GlobalTheory.LvT
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
namespace GlobalTheory.LvT
namespace ArchimedeanSignatureMatching
theorem _root_.solution {P : Pend X} (h : ArchimedeanSignatureMatching P) (τ : D.what₂.Tau)
    {f : MvPolynomial (Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ} (hf : f ∈ delSq ℂ _ (X.fm.lam D.R.m τ)) :
    (normFock (X.fm.sg τ) (P.br τ f) (P.br τ f)).re ≤ X.fm.beOn τ ^ 2 * (normFock (X.fm.lam D.R.m τ) f f).re := by
  rcases eq_or_ne f 0 with rfl | h0
  · simp [normFock, Formalism.REAL.fockF]
  have hb := normFock_self_pos (X.fm.lam D.R.m τ) h0
  have ha := normFock_self_re_nonneg' (X.fm.sg τ) (P.br τ f)
  have hle : Real.sqrt ((normFock (X.fm.sg τ) (P.br τ f) (P.br τ f)).re /
      (normFock (X.fm.lam D.R.m τ) f f).re) ≤ X.fm.beOn τ := by
    rw [P.beOn_eq τ]
    unfold opNorm
    exact le_csSup (h.bddAbove τ) ⟨f, ⟨hf, h0⟩, rfl⟩
  have hsq : (normFock (X.fm.sg τ) (P.br τ f) (P.br τ f)).re / (normFock (X.fm.lam D.R.m τ) f f).re ≤
      X.fm.beOn τ ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg ha hb.le)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [div_le_iff₀ hb] at hsq
end ArchimedeanSignatureMatching
end GlobalTheory.LvT
