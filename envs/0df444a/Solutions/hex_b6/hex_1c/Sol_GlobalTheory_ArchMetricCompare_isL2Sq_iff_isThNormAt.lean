-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.isL2Sq_iff_isThNormAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:20:55.396364+00:00
-- url     : https://prove2.me/submissions/de3dc9e1-65aa-42a9-b233-e72275ed74b9

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_f1.hex_c5.Thm_GlobalTheory_ArchMetricCompare_val_via
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_ArchMetricCompare_val_rigPull
import Theorems.hex_a3.hex_3b.Thm_GlobalTheory_ArchMetricCompare_val_rig
import Theorems.hex_e3.hex_09.Thm_GlobalTheory_ArchMetricCompare_val_spMap
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_ArchMetricCompare_carry_fr
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_ArchMetricCompare_carry_isAH
import Theorems.hex_a7.hex_8c.Thm_GlobalTheory_ArchMetricCompare_volume_ne
import Theorems.hex_ac.hex_14.Thm_GlobalTheory_ArchMetricCompare_integrableOn_weight
import Theorems.hex_7a.hex_69.Thm_GlobalTheory_ArchMetricCompare_g_eq
import Theorems.hex_51.hex_5f.Thm_GlobalTheory_ArchMetricCompare_isGen_of_maps
import Theorems.hex_94.hex_2f.Thm_GlobalTheory_KeyPow_appLE_eq_of_stalk
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {K₁ : Type} [Field K₁]
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution (P : Out.PolAV (Sp K₁)) (rig : LB.Gen (P.L.pull (eSec P.A))) (σ : K₁ →+* ℂ) (s : P.L.Sec)
    (v : ℝ) : IsL2SquareIntegralProblem P rig σ s v ↔ IsThNormAt P rig s σ v := by
  constructor
  · rintro ⟨hr, A', _, φ, u, Hm, χ, θ, Fd, h, hAH, h0, hθ, hF, -, -, -, rfl⟩
    have hL' := pull_isLB P.isLB φ
    haveI : IsCommMonObj A' := (pullPol P h).isAb.comm
    have he : eSec A' ≫ φ = spMap σ ≫ eSec P.A := PolBaseChange.eSec_comm h
    have hr' : (rigPullOf φ (spMap σ) he P.L rig).IsGen :=
      Out.LBxP.isGen_pullAlong P.L φ (spMap σ) (fun _ : PUnit => eSec P.A) (fun _ => 1)
        (fun _ => eSec A') (fun _ => he) rig hr
    obtain ⟨th', hth'⟩ := sec_pull_down ((isGen_iff _).1 (idIso_isGen hL')) P.isLB hL' s
    have hth := KeyPow.appLE_eq_of_stalk _ s th' (hth' _ (𝟙 _))
    refine ⟨pullPol P h, _, th', φ, he, idIso _, h, idIso_isGen hL', fun p => hr' p.1 p.2, hth, u, Hm, χ, θ, Fd, hAH,
      fun j hj => ?_, fun j z hz => ?_, hF, rfl⟩
    · have hj' : ⊤ ≤ (P.L.pull (eSec P.A)).U fun _ => j PUnit.unit PUnit.unit :=
        (le_spMap_iff σ _).1 (hj.trans (rigPull_le φ (spMap σ) he P.L j))
      exact (h0 _ hj').trans ((val_spMap σ _ hj' _).symm.trans
        (val_rigPull he rig (j PUnit.unit PUnit.unit) hj).symm)
    · have e := val_via _ s th' hth (u.ex z).left (j PUnit.unit) j ((top_le_preimage_inf _ _ _).2 ⟨hz, hz⟩)
      refine Eq.trans ?_ (hθ (j PUnit.unit) z ((le_pull_iff _ _ _ _).1 hz))
      rw [e]
      exact ((congrArg (· * _) (val_g_self hL' _ j hz)).trans (_root_.one_mul _)).symm
  · rintro ⟨P', rig', th', φ, he, w, h, hw, hm, hth, u, Hm, χ, θ, Fd, hAH, hR, hfn, hF, rfl⟩
    refine ⟨isGen_of_maps he hw hm, ?_⟩
    have hg := g_eq h
    have hM := pull_isLB P.isLB φ
    have h0 : ∀ i : P.L.ι, ⊤ ≤ (P.L.pull (eSec P.A)).U (fun _ => i) → (carry u P'.isLB hM hw).fr (fun _ => i) 0 =
        σ (valR (A := K₁) (𝟙 (Sp K₁)) ((P.L.pull (eSec P.A)).U (fun _ => i)) (rig.s (fun _ => i)).val) := by
      intro i hi
      have z : (u.ex 0).left = eSec P'.A := TangentOrigin.ex_zero_left u
      obtain ⟨k, hk⟩ := exists_chart_at P'.isLB (show Sp ℂ ⟶ _ from eSec P'.A)
      have c : ⊤ ≤ (show Sp ℂ ⟶ _ from eSec P'.A) ⁻¹ᵁ (P.L.pull φ).U fun _ => i :=
        (le_pull_iff _ _ _ _).2 (he ▸ (le_pull_iff _ _ _ _).1 ((le_spMap_iff σ _).2 hi))
      rw [← val_spMap σ _ hi, val_rig he w rig' rig hm i k ((top_le_preimage_inf _ _ _).2 ⟨c, hk⟩),
        carry_fr u P'.isLB hM hw (fun _ => i) k 0 (by rw [z]; exact c) (by rw [z]; exact hk), z, hR (fun _ => k) fun p hp => mem_pull.2 (hk hp)]
    have h1 : ∀ (i : P.L.ι) (z : Fin P'.g → ℂ), ⊤ ≤ ((u.ex z).left ≫ φ) ⁻¹ᵁ P.L.U i →
        valAt' ((u.ex z).left ≫ φ) (P.L.U i) (s.f i) = θ z * (carry u P'.isLB hM hw).fr (fun _ => i) z := by
      intro i z hi
      obtain ⟨k, hk⟩ := exists_chart_at P'.isLB (u.ex z).left
      have c : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (P.L.pull φ).U fun _ => i := (le_pull_iff _ _ _ _).2 hi
      rw [val_via w s th' hth _ i k ((top_le_preimage_inf _ _ _).2 ⟨c, hk⟩), carry_fr u P'.isLB hM hw (fun _ => i) k z c hk,
        hfn k z hk, mul_left_comm]
    obtain ⟨A, isAb, g, sm, L, isLB, rigid, sym, ample, ktriv⟩ := P
    obtain rfl : P'.g = g := hg
    exact ⟨P'.A, inferInstance, φ, carry u P'.isLB hM hw, Hm, χ, θ, Fd, h, carry_isAH _ _ hw hAH, h0, h1, hF,
      (volume_ne u hF).1, (volume_ne u hF).2, integrableOn_weight P'.isLB hAH hfn hF, rfl⟩
end GlobalTheory.ArchMetricCompare
