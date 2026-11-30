-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:10:37.100698+00:00
-- url     : https://prove2.me/submissions/c3d9742b-2aeb-459f-89fe-6b73eba6c65d

import Mathlib
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Theorems.hex_8d.hex_63.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_X_X
import Theorems.hex_3d.hex_4b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_z_X
import Theorems.hex_3a.hex_ba.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mem_Qsp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Matrix Module
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
private theorem hT_swap_eq_star (x y : S.V) : S.hT y x = star (S.hT x y) := by
  first
  | exact (S.herm x y).symm
  | exact (S.herm.eq x y).symm
  | simpa using (S.herm x y).symm
private theorem finrank_add_finrank_orth_le (U : Submodule E S.V) :
    finrank E U + finrank E (Lat.orth S U) ≤ finrank E S.V := by
  classical
  let b := Module.finBasis E U
  let ψ : S.V →ₗ[E] (Fin (finrank E U) → E) := LinearMap.pi (fun i => S.hT ((b i : U) : S.V))
  have hker : LinearMap.ker ψ = Lat.orth S U := by
    ext y
    simp only [LinearMap.mem_ker, Lat.orth, Submodule.mem_iInf]
    constructor
    · intro hy x hx
      have hyi : ∀ i, S.hT ((b i : U) : S.V) y = 0 := fun i => by
        simpa [ψ] using congrFun hy i
      have hxs : x = ∑ i, b.repr ⟨x, hx⟩ i • ((b i : U) : S.V) := by
        have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [hxs, map_sum, LinearMap.sum_apply]
      simp [LinearMap.map_smulₛₗ, hyi]
    · intro h
      funext i
      simpa [ψ] using h _ (b i).2
  have hrange : LinearMap.range ψ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : Fin (finrank E U) → E := fun i => f (fun j => if i = j then 1 else 0) with hc
    have hfw : ∀ w, f w = ∑ i, w i * c i := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ f w]; simp [c, smul_eq_mul]
    have hu : (∑ i, star (c i) • ((b i : U) : S.V)) = 0 := by
      apply S.nondeg.1
      intro y
      have h1 : f (ψ y) = 0 := hf (LinearMap.mem_range_self ψ y)
      rw [hfw] at h1
      rw [map_sum, LinearMap.sum_apply]
      simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, star_star, LinearMap.smul_apply, smul_eq_mul]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ψ, mul_comm]
    have hli : LinearIndependent E (fun i => ((b i : U) : S.V)) :=
      b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    have hc0 : ∀ i, c i = 0 := by
      intro i
      have := (Fintype.linearIndependent_iff.1 hli) (fun i => star (c i)) hu i
      simpa using this
    apply hf0
    exact LinearMap.ext fun w => by simp [hfw, hc0]
  have := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top, Module.finrank_fin_fun, hker] at this
  omega
private theorem finrank_sup_span_singleton_of_not_mem' (A : Submodule E S.V) {w : S.V} (hw : w ∉ A) :
    finrank E ↥(A ⊔ Submodule.span E {w}) = finrank E A + 1 := by
  have hw0 : w ≠ 0 := fun h => hw (h ▸ A.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span E {w})
  have hinf : A ⊓ Submodule.span E {w} = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu.2
    rw [Submodule.mem_bot]
    by_contra hc0
    have hc : c ≠ 0 := by rintro rfl; exact hc0 (zero_smul _ _)
    apply hw
    have := A.smul_mem c⁻¹ hu.1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at this
  exact this
end Formalism.L2.SG.NGCut.NormalVectorPairings
end
end

set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (F : FlagG S r T) (hT : T ≠ 0) (H : Submodule E S.V) (hXH : ∀ x ∈ F.X, ∀ h ∈ H, S.hT x h = 0)
    (hzH : ∀ h ∈ H, S.hT F.z h = 0) (hdisj : ∀ x ∈ F.X, x ∈ H → x = 0)
    (hdim : finrank E H + 2 * r + 2 = finrank E S.V) {y0 v : S.V} (hy0 : y0 ∈ Qsp F H)
    (hy00 : brS S y0 y0 ≠ 0) (hv : v ∈ Qsp F H) (hvy : brS S v y0 = 0) : v ∈ F.X := by
  classical
  have hXQ : F.X ≤ Qsp F H := by
    intro x hx
    rw [mem_Qsp]
    refine ⟨fun x' hx' => hT_X_X F hx' hx, hT_z_X F hx, fun h hh => ?_⟩
    rw [hT_swap_eq_star, hXH x hx h hh, star_zero]
  have hXr : finrank E F.X = r := by
    show finrank E (Submodule.span E (Set.range F.e)) = r
    rw [finrank_span_eq_card F.e_indep, Fintype.card_fin]
  have hzXH : F.z ∉ F.X ⊔ H := by
    intro hz
    obtain ⟨x, hx, h, hh, hxh⟩ := Submodule.mem_sup.1 hz
    have h1 : S.hT F.z F.z = 0 := by
      calc S.hT F.z F.z = S.hT F.z (x + h) := by rw [hxh]
        _ = 0 := by rw [map_add, hT_z_X F hx, hzH h hh, add_zero]
    have := F.z_norm
    rw [h1] at this
    exact hT (neg_eq_zero.1 this.symm)
  have hXH_fin : finrank E ↥(F.X ⊔ H) = r + finrank E H := by
    have := Submodule.finrank_sup_add_finrank_inf_eq F.X H
    have hinf : F.X ⊓ H = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; exact hdisj x hx.1 hx.2
    rw [hinf, finrank_bot, add_zero, hXr] at this
    exact this
  have hU : F.X ⊔ Submodule.span E {F.z} ⊔ H = (F.X ⊔ H) ⊔ Submodule.span E {F.z} :=
    sup_right_comm _ _ _
  have hU_fin : finrank E ↥(F.X ⊔ Submodule.span E {F.z} ⊔ H) = r + finrank E H + 1 := by
    rw [hU, finrank_sup_span_singleton_of_not_mem' _ hzXH, hXH_fin]
  have hQ : finrank E (Qsp F H) ≤ r + 1 := by
    have := finrank_add_finrank_orth_le (F.X ⊔ Submodule.span E {F.z} ⊔ H)
    show finrank E (Lat.orth S (F.X ⊔ Submodule.span E {F.z} ⊔ H)) ≤ r + 1
    omega
  have hy0X : y0 ∉ F.X := fun h => hy00 (hT_X_X F h h)
  have hle : F.X ⊔ Submodule.span E {y0} ≤ Qsp F H :=
    sup_le hXQ (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy0)
  have hfin2 : finrank E ↥(F.X ⊔ Submodule.span E {y0}) = r + 1 := by
    rw [finrank_sup_span_singleton_of_not_mem' _ hy0X, hXr]
  have heq : F.X ⊔ Submodule.span E {y0} = Qsp F H :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [← heq] at hv
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h1 : S.hT y0 x = 0 := by
    rw [hT_swap_eq_star, ((mem_Qsp F H).1 hy0).1 x hx, star_zero]
  have h2 : c * S.hT y0 y0 = 0 := by
    have := hvy
    simp only [brS, map_add, map_smul, smul_eq_mul, h1, zero_add] at this
    exact this
  have hc : c = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hy00
  simpa [hc] using hx
end Formalism.L2.SG.NGCut.NormalVectorPairings
