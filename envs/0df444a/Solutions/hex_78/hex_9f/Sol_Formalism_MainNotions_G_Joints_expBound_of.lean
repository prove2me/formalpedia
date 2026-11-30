-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.expBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:07:56.522794+00:00
-- url     : https://prove2.me/submissions/95ee806a-8cc6-4f1e-b660-675458c3c436

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_e2.hex_e2.Thm_Formalism_BasicNotions_gat_ellWt_lamAt_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_63.Thm_P2M_Formalism_BasicNotions_ParameterChoice__four_le_a_8028422e74fd
import Theorems.hex_08.hex_bb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84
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
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G Formalism.BasicNotions
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (Ce : ℝ) (hCe : 1 ≤ Ce) (hEp : EpDef X Ce)
    (P : ParameterChoice' D L) (T : GatTies D) : ExpBoundG D X := by
  intro u w hg
  have hk := T.gat_k u w hg
  have ha4 : (4 : ℝ) ≤ L.sc.a := P.four_le_a
  have hka : (D.R.k : ℝ) ≤ L.sc.a := P.k_le_a
  have hk5 : (5 : ℝ) ≤ (D.R.k : ℝ) := P.five_le_k

  have hpos : ∀ v (s : Fin ((D.gat u w hg).P.n' v)),
      (wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s) : ℝ) ≤
        (D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a := by
    intro v s
    have hprime : (D.what₂.places.resChar w).Prime := ((D.gat u w hg).P.setting v).prime
    have hp1 : (1 : ℝ) < (D.what₂.places.resChar w : ℝ) := by exact_mod_cast hprime.one_lt
    have hl := gat_ellWt_lamAt_le P T u w hg v s
    have hloga : 0 ≤ Real.logb (D.what₂.places.resChar w) L.sc.a := Real.logb_nonneg hp1 (by linarith)
    unfold wExp deF N0
    set kk := (D.gat u w hg).P.m + 1 with hkk_def
    have hkk : (kk : ℝ) = D.R.k := by exact_mod_cast hk
    set ℓ := ellWt (lamAt ((D.gat u w hg).P.lam0 v) s) with hℓ
    have hN0 : (((kk * (kk - 1) / 2 : ℕ)) : ℝ) ≤ (kk : ℝ) ^ 2 / 2 := by
      have h1 : (((kk * (kk - 1) / 2 : ℕ)) : ℝ) ≤ ((kk * (kk - 1) : ℕ) : ℝ) / 2 := Nat.cast_div_le
      have h2 : ((kk * (kk - 1) : ℕ) : ℝ) ≤ (kk : ℝ) ^ 2 := by
        have : kk * (kk - 1) ≤ kk * kk := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        calc ((kk * (kk - 1) : ℕ) : ℝ) ≤ ((kk * kk : ℕ) : ℝ) := by exact_mod_cast this
          _ = (kk : ℝ) ^ 2 := by push_cast; ring
      linarith
    have hk5' : (5 : ℝ) ≤ (kk : ℝ) := by rw [hkk]; exact hk5
    have hn1 : 1 ≤ ℓ + kk - 1 := by
      have : (5 : ℕ) ≤ kk := by exact_mod_cast hk5'
      omega
    have hlog : ((Nat.log (D.what₂.places.resChar w) (ℓ + kk - 1) : ℕ) : ℝ) ≤
        2 * Real.logb (D.what₂.places.resChar w) L.sc.a := by
      refine (Real.natLog_le_logb _ _).trans ?_
      have hcast : (((ℓ + kk - 1 : ℕ)) : ℝ) ≤ L.sc.a ^ 2 := by
        have e : (((ℓ + kk - 1 : ℕ)) : ℝ) = (ℓ : ℝ) + (kk : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e, hkk]; nlinarith
      calc Real.logb (D.what₂.places.resChar w) (((ℓ + kk - 1 : ℕ)) : ℝ)
          ≤ Real.logb (D.what₂.places.resChar w) (L.sc.a ^ 2) :=
            Real.logb_le_logb_of_le hp1 (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) hcast
        _ = 2 * Real.logb (D.what₂.places.resChar w) L.sc.a := by
            rw [Real.logb_pow]; push_cast; ring
    push_cast
    rw [← hkk]
    calc (((kk * (kk - 1) / 2 : ℕ)) : ℝ) * ((Nat.log (D.what₂.places.resChar w) (ℓ + kk - 1) : ℕ) : ℝ)
        ≤ ((kk : ℝ) ^ 2 / 2) * (2 * Real.logb (D.what₂.places.resChar w) L.sc.a) :=
          mul_le_mul hN0 hlog (Nat.cast_nonneg _) (by positivity)
      _ = (kk : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a := by ring

  have hcard : (∑ v, ((D.gat u w hg).P.n' v : ℝ)) = (D.R.f : ℝ) := by
    have h1 : (∑ v, (D.gat u w hg).P.n' v) = Fintype.card (Σ v : Fin (D.gat u w hg).P.nV, Fin ((D.gat u w hg).P.n' v)) := by
      rw [Fintype.card_sigma]; simp
    have h2 : Fintype.card (Σ v : Fin (D.gat u w hg).P.nV, Fin ((D.gat u w hg).P.n' v)) = D.R.f := by
      rw [Fintype.card_congr (T.gat_pos u w hg), D.what₂.card_Tau]
    rw [← Nat.cast_sum, h1, h2]
  have hsum : ((∑ v, ∑ s : Fin ((D.gat u w hg).P.n' v),
      wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s) : ℕ) : ℝ) ≤
      (D.R.f : ℝ) * ((D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a) := by
    push_cast
    calc (∑ v, ∑ s : Fin ((D.gat u w hg).P.n' v),
          ((wExp (D.what₂.places.resChar w) (D.gat u w hg).P.m (lamAt ((D.gat u w hg).P.lam0 v) s) : ℕ) : ℝ))
        ≤ ∑ v, ∑ _s : Fin ((D.gat u w hg).P.n' v), (D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun s _ => hpos v s
      _ = (∑ v, ((D.gat u w hg).P.n' v : ℝ)) * ((D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_mul]
      _ = _ := by rw [hcard]
  rw [hEp]
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
  have hloga : 0 ≤ Real.logb (D.what₂.places.resChar w) L.sc.a :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_natCast_nonneg _)
  have hx : 0 ≤ (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a := by positivity
  calc _ ≤ (D.R.f : ℝ) * ((D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a) := hsum
    _ = 1 * ((D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a) := by ring
    _ ≤ Ce * ((D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb (D.what₂.places.resChar w) L.sc.a) :=
        mul_le_mul_of_nonneg_right hCe hx
    _ = _ := by ring
end Formalism.MainNotions.G.Joints
