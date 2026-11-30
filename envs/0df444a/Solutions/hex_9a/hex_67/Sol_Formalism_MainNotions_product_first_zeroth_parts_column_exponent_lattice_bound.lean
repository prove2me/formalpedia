-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.column_exponent_lattice_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:01:00.854326+00:00
-- url     : https://prove2.me/submissions/2dec691e-ef81-4745-8a0f-7a15ae5120f4

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_6d.hex_b1.Thm_Formalism_MainNotions_product_first_zeroth_parts_emb_mem
import Theorems.hex_7b.hex_e6.Thm_Formalism_MainNotions_product_first_zeroth_parts_sT_cast
import Theorems.hex_bd.hex_98.Thm_Formalism_MainNotions_product_first_zeroth_parts_colT_eq
import Theorems.hex_89.hex_a1.Thm_Formalism_MainNotions_product_first_zeroth_parts_Ex_eq
import Theorems.hex_ea.hex_93.Thm_Formalism_MainNotions_product_first_zeroth_parts_chain_comm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (hS : HidaSetting D u) (hF : FiSt D u) (hKF : KFi D u) (h3 : PointsLemma D u C)
    (h4 : LevelChainUOperatorCommutation D u) : ∀ w, OverT D u w →
    ∃ e : ℕ, (e : ℝ) ≤ D.R.m * (4 * ∑ τ, (Wt D u τ : ℝ) + C * D.R.f * D.R.N D.R.m) +
        ∑ v ∈ VV D u w, ((D.R.t : ℝ) + 1 + 2 * Wt D u ((D.fm u).tauOf w v) + C * D.R.N D.R.m) *
          ((D.R.m : ℝ) * (D.R.m + 1) / 2) ∧
      Into D u w (fun φ => tpow D u e • colT D u φ) (Nlam D u w) ((D.fm u).S D.R.m w) := by
  intro w hw
  set l := (VV D u w).toList with hl
  have hUl : ∀ i, Uprod D u i w = Ul D u i l := fun i => rfl

  have hint : ∀ j, j ≤ D.R.m → ∃ E1 : ℕ, (E1 : ℝ) ≤ j * (4 * ∑ τ, (Wt D u τ : ℝ) + C * D.R.f * D.R.N D.R.m) ∧
      ∀ x ∈ (D.fm u).S 0 w, ∃ y ∈ (D.fm u).S j w,
        (D.fm u).emb j y = ((D.mem u).A.T : ℂ) ^ E1 • chUK D u l j ((D.fm u).emb 0 x) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, by simp, fun x hx => ⟨x, hx, by simp [chUK]⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨E1, hE1, hI⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨e1, he1, hI1⟩ := ((h3 w hw).1 j hj).2.2
      refine ⟨E1 + e1, by push_cast; linarith, fun x hx => ?_⟩
      obtain ⟨y, hy, hy'⟩ := hI x hx
      obtain ⟨z, hz, hz'⟩ := hI1 y hy
      refine ⟨z, hz, ?_⟩
      rw [hz', hy', hUl]
      show tpow D u e1 • Ul D u (j + 1) l (KT D u j (_ • chUK D u l j _)) =
        _ • Ul D u (j + 1) l (KT D u j (chUK D u l j _))
      rw [map_smul, map_smul, smul_smul, pow_add, mul_comm]; rfl
  obtain ⟨E1, hE1, hI⟩ := hint D.R.m le_rfl
  have hexp : 0 ≤ LT.expT D u w := by
    unfold LT.expT
    refine mul_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg (fun v hv => hS.2.2 _ ?_))
    unfold LT.VVT at hv
    split_ifs at hv with hs
    · exact (Finset.mem_filter.mp hv).2
    · simp at hv
  obtain ⟨n0, hn0⟩ := Int.eq_ofNat_of_zero_le hexp
  refine ⟨E1 + sT D.R * l.length * Ex D.R.m 0, ?_, fun z hz => ?_⟩
  · have h1 : ((Ex D.R.m 0 : ℕ) : ℝ) = (D.R.m : ℝ) * (D.R.m + 1) / 2 := by
      have := Ex_eq D.R.m 0
      have h' : (2 : ℝ) * (Ex D.R.m 0 : ℝ) = 2 * D.R.m * 0 + D.R.m * (D.R.m + 1) := by exact_mod_cast this
      linarith
    have h2 : ((sT D.R * l.length * Ex D.R.m 0 : ℕ) : ℝ) =
        ∑ v ∈ VV D u w, (((D.R.t : ℝ) + 1) / 2) * ((D.R.m : ℝ) * (D.R.m + 1) / 2) := by
      rw [Finset.sum_const, hl, Finset.length_toList]; push_cast; rw [sT_cast, h1, nsmul_eq_mul]; ring
    push_cast at h2 ⊢
    rw [h2]
    refine add_le_add hE1 (Finset.sum_le_sum (fun v _ => ?_))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hW : (0 : ℝ) ≤ (Wt D u ((D.fm u).tauOf w v) : ℝ) := Nat.cast_nonneg _
    have hN : (0 : ℝ) ≤ C * (D.R.N D.R.m : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
    have ht : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨x, hx, hzx⟩ := hz
    obtain ⟨y, hy, hy'⟩ := hI x hx.1
    have hc := chain_comm hF hKF h4 l D.R.m le_rfl 0 _ (emb_mem 0 x)
    rw [pow_zero, Module.End.one_apply, zero_add] at hc
    have hTm : (((D.mem u).A.T : ℕ) : D.what₂.LL) ^ n0 ∈ Ow D w := Subring.pow_mem _ (natCast_mem _ _) _
    refine ⟨(⟨_, hTm⟩ : Ow D w) • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [Subring.smul_def, LinearMap.map_smulₛₗ, hy', ← hc]
    show _ = tpow D u _ • colT D u _
    rw [colT_eq, hzx, hn0, show LT.Uprod D u 0 w = Ul D u 0 l from rfl]
    simp only [LinearMap.smul_apply, map_smul, smul_smul, tpow, map_pow, map_natCast, zpow_natCast]
    congr 1
    rw [pow_add, ← pow_mul, ← pow_mul]; ring
end Formalism.MainNotions.product_first_zeroth_parts
