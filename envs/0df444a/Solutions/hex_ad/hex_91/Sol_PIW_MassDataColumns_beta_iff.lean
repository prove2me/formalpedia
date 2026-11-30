-- Prove2me | solution 1 for PIW.MassDataColumns.beta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:47:23.01927+00:00
-- url     : https://prove2.me/submissions/6cd4ee7b-674a-4382-b697-41a28c60800e

import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
import Definitions.hex_82.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelClauseAdaptedBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_1d.Thm_MassDataIdxRed_glRed_coe
import Theorems.hex_13.hex_54.Thm_PIW_MassDataColumns_bwd_col
import Theorems.hex_43.hex_db.Thm_PIW_MassDataColumns_fwd_col
import Theorems.hex_68.hex_68.Thm_PIW_MassDataColumns_theta_eps_one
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
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
    (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (hθ : IsSplitEquiv X p θ) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))
    (hLB : LatBasis X p θ (reindex₂ X p Q))
    (hy1 : ∀ s, ¬ IsW s → ((Q⁻¹ : GL (Idx D.R.rS D.R.k) (FpX X p)) : Matrix (Idx D.R.rS D.R.k) (Idx D.R.rS D.R.k) (FpX X p)) *ᵥ
        (pr1 θ (ratV (F := X.B.I.F) (FpX X p) (vecAt (frameOf X u) s)) ∘ (idxEquiv X).symm) =
          (Pi.single s (1 : FpX X p) : Idx D.R.rS D.R.k → FpX X p))
    (hW : WClause X hb u p θ Q) (x : KvH X u p.1) (B : GL (Fin D.R.k) (Op X p))
    (hYc : ∀ v, crd X p θ Q ((Ymat X u p x : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) *ᵥ v) =
      hEmb D.R.rS ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)).map (algebraMap (Op X p) (FpX X p))) *ᵥ
        crd X p θ Q v)
    (π : Op X p →+* ZMod (gOf p)) (hπk : RingHom.ker π = Ideal.span {((gOf p : ℕ) : Op X p)}) :
    (∀ i : Fin D.R.k, InModP X p X.B.g ((Set.range fun b => PI.FinKW.vecV X.B.I p.1 (X.e0 b)) ∪
        (fun j' => PI.FinKW.vecV X.B.I p.1 (X.bw j')) '' {j' | j'.1 < i.1})
      (((((Amat X hb u p)⁻¹ * Ymat X u p x * Amat X hb u p : GL (Fin X.B.I.n) (TpX X p)) :
          Matrix (Fin X.B.I.n) (Fin X.B.I.n) (TpX X p)) - 1) *ᵥ PI.FinKW.vecV X.B.I p.1 (X.bw i))) ↔
      MassDataIdxRed.glRed π B ∈ Formalism.DoubleCosetMeasures.upUniG (ZMod (gOf p)) D.R.k := by
  have hinj : Function.Injective (algebraMap (Op X p) (FpX X p)) := Subtype.val_injective

  have key : ∀ a b : Fin D.R.k,
      InG X p (algebraMap (Op X p) (FpX X p) ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b) -
          if a = b then 1 else 0) ↔
        π ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b) = if a = b then 1 else 0 := by
    intro a b
    have e : (algebraMap (Op X p) (FpX X p) ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b) -
        if a = b then 1 else 0) = algebraMap (Op X p) (FpX X p)
          ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b - if a = b then 1 else 0) := by
      split_ifs <;> simp
    rw [e]
    constructor
    · rintro ⟨y, hy⟩
      have h1 : (B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b - (if a = b then 1 else 0) =
          y * ((gOf p : ℕ) : Op X p) := hinj (by rw [hy, map_mul, map_natCast, mul_comm]; rfl)
      have h2 : (B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b - (if a = b then 1 else 0) ∈
          RingHom.ker π := by
        rw [hπk, Ideal.mem_span_singleton']; exact ⟨y, h1.symm⟩
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
      split_ifs at h2 ⊢ <;> simpa using h2
    · intro h
      have h2 : (B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b - (if a = b then 1 else 0) ∈
          RingHom.ker π := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]; split_ifs at h ⊢ <;> simpa using h
      rw [hπk, Ideal.mem_span_singleton'] at h2
      obtain ⟨y, hy⟩ := h2
      exact ⟨y, by rw [← hy, map_mul, map_natCast, mul_comm]; rfl⟩
  have hBint : ∀ a b, ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)).map
      (algebraMap (Op X p) (FpX X p))) a b ∈ p.1.adicCompletionIntegers X.B.I.F :=
    fun a b => ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) a b).2
  rw [show (MassDataIdxRed.glRed π B ∈ Formalism.DoubleCosetMeasures.upUniG (ZMod (gOf p)) D.R.k) ↔
      Formalism.DoubleCosetMeasures.IsUpUni ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)).map π) by
    rw [← MassDataIdxRed.glRed_coe]; exact Iff.rfl]
  constructor
  · intro h
    have hcol : ∀ i j : Fin D.R.k, i ≤ j → InG X p (algebraMap (Op X p) (FpX X p)
        ((B : Matrix (Fin D.R.k) (Fin D.R.k) (Op X p)) j i) - if j = i then 1 else 0) :=
      fun i j hij => fwd_col (hLB := hLB) (hy1 := hy1) (hW := hW) (x := x) (hBint := hBint)
        (hYc := hYc) (i := i) (j := j) (hij := hij) (h := h i)
    refine ⟨fun a b hba => ?_, fun a => ?_⟩
    · have := (key a b).1 (hcol b a hba.le)
      have hne : a ≠ b := ne_of_gt (show b < a from hba)
      rw [if_neg hne] at this
      simpa using this
    · have := (key a a).1 (hcol a a le_rfl)
      simpa using this
  · rintro ⟨hU, hD⟩ i
    refine bwd_col (hLB := hLB) (hε := theta_eps_one (hθ := hθ) (hW := hW) (i := i)) (hW := hW)
      (x := x) (hYc := hYc) (i := i) (hcol := fun j hij => (key j i).2 ?_)
    rcases hij.lt_or_eq with h | h
    · rw [if_neg h.ne']; simpa using hU h
    · subst h; rw [if_pos rfl]; simpa using hD i
end PIW.MassDataColumns
