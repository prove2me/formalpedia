-- Prove2me | solution 2 for GlobalTheory.MomT.CosetBar.clo_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:56:09.049556+00:00
-- url     : https://prove2.me/submissions/e4b63420-3686-4944-a1ba-3f35eec5ce96

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Theorems.hex_9e.hex_91.Thm_GlobalTheory_MomT_CosetBar_mem_scl
import Theorems.hex_9d.hex_6b.Thm_GlobalTheory_MomT_CosetBar_nat_smul_mem
import Theorems.hex_4f.hex_37.Thm_GlobalTheory_MomT_CosetBar_lamC_mul
import Theorems.hex_59.hex_e4.Thm_GlobalTheory_MomT_CosetBar_lamC_sum
import Theorems.hex_a3.hex_47.Thm_P2M_GlobalTheory_MomT_CosetBar_lamC_zero__5337de9a808b
import Theorems.hex_52.hex_77.Thm_GlobalTheory_MomT_CosetBar_brkE_add_right
import Theorems.hex_e2.hex_c8.Thm_GlobalTheory_MomT_CosetBar_char_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_32.hex_7b.Thm_GlobalTheory_MomT_ThShape_nat_smul_mem
import Theorems.hex_07.hex_07.Thm_GlobalTheory_MomT_clo_comb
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.CosetBar
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (M : AddSubgroup (HomE X.E a b))
    (hsd : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, imH A x y = n)
    (hadj : ∀ (r : X.E) (x y : HomE X.E a b), imH A (r • x) y = imH A x (star r • y))
    (hq : ∀ y t : HomE X.E a b, brkE A y t ∈ TaylorLogMetric.Qbar)
    {u : X.E} (hu : u * star u = 1) {N₀ N₁ : ℕ} (hpu : ∀ y ∈ M, (p : X.E) • u • y ∈ M) (hN : Nat.Coprime N₁ p) (hd : N₀ ∣ N₁)
    {R : Finset (HomE X.E a b)} (hR : IsReps M (scl ((N₁ : X.E) * u) M) R) {t : HomE X.E a b} (ht : (N₁ : X.E) • t ∈ M)
    {I : Type} (tab : HomE X.E a b → I → ℂ_[p]) (J : HomE X.E a b → I → ℂ_[p])
    (hJ : InIntClosure (M : Set (HomE X.E a b)) (fun x (k : HomE X.E a b × I) =>
      TaylorLogMetric.lamC lam (brkE A (((N₀ : X.E) * u) • k.1) x) * tab x k.2) {k | k.1 ∈ M} fun k => J (((N₀ : X.E) * u) • k.1) k.2)
    {γ : ℂ} (hγ : γ ∈ TaylorLogMetric.Qbar) (hγ1 : ‖TaylorLogMetric.lamC lam (γ * R.card)‖ ≤ 1) (Sup : Set (HomE X.E a b))
    (hSup : ∀ x, (N₁ : X.E) • (x - t) ∈ scl u M → x ∈ Sup) :
    InIntClosure Sup tab Set.univ fun m => ∑ y ∈ R, TaylorLogMetric.lamC lam (γ * brkE A y (-t)) * J y m := by
  have hp : p.Prime := Fact.out
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  obtain ⟨k, rfl⟩ := hd
  have hN0 : (N₀ : X.E) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h] at hN
    exact hp.one_lt.ne' (by simpa using hN)
  have hc : ∀ y : HomE X.E a b, ((N₀ : X.E) * u) • ((N₀ : X.E) * u)⁻¹ • y = y := fun y => smul_inv_smul₀ (mul_ne_zero hN0 hu0) y
  have hs : ∀ x ∈ M, ((N₀ * k : ℕ) : X.E) • (x - t) ∈ M := fun x hx => by
    rw [smul_sub]; exact sub_mem (nat_smul_mem M _ hx) ht
  have := clo_comb (Sup' := Sup) (tab' := tab) (M' := Set.univ) hJ R (fun y _ => TaylorLogMetric.lamC lam (γ * brkE A y (-t)))
    (fun y m => (((N₀ : X.E) * u)⁻¹ • y, m)) (by
      intro y hy m _
      obtain ⟨z, hz, rfl⟩ := mem_scl.1 (hR.1 y hy)
      change ((N₀ : X.E) * u)⁻¹ • (((N₀ * k : ℕ) : X.E) * u) • z ∈ M
      rw [smul_smul, show ((N₀ : X.E) * u)⁻¹ * (((N₀ * k : ℕ) : X.E) * u) = k by push_cast; field_simp]
      exact nat_smul_mem M k hz)
    (fun x => TaylorLogMetric.lamC lam (γ * ∑ y ∈ R, brkE A y (x - t))) (fun x hx => by
      rcases char_sum A M hsd hadj hu hpu hN hR (hs x hx) with h | ⟨h, -⟩
      · simp [h, lamC_zero']
      · rwa [h]) (fun x hx hn => by
      rcases char_sum A M hsd hadj hu hpu hN hR (hs x hx) with h | ⟨-, h⟩
      · simp [h, lamC_zero']
      · exact absurd (hSup x h) hn) (fun x _ m _ => by
      rw [Finset.mul_sum, lamC_sum _ _ _ (fun y _ => mul_mem hγ (hq _ _)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hc]
      rw [← mul_assoc, ← lamC_mul lam (mul_mem hγ (hq _ _)) (hq _ _), mul_assoc γ, ← brkE_add_right, neg_add_eq_sub])
  simpa only [hc] using this
end GlobalTheory.MomT.CosetBar
