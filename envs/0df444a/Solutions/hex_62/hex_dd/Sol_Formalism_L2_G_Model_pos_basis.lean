-- Prove2me | solution 1 for Formalism.L2.G.Model.pos_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:08.914697+00:00
-- url     : https://prove2.me/submissions/5a6e3bbe-481f-4982-b6f1-d99f772d9375

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ad.hex_60.Thm_Formalism_GradedWeylDivisibility_nablaLDiag
import Theorems.hex_1d.hex_5d.Thm_Formalism_GradedWeylDivisibility_nablaLKBasis
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_06.hex_61.Thm_Formalism_MainNotions_G_LatticeSystems_lb_basis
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m r : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det) :
    ∃ (X : ↥(ssIdx (m + 1) (m + 1) (nuOf lam)) → MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)
      (π : ↥(ssIdx (m + 1) (m + 1) (nuOf lam)) → ℤ),
      LinearIndependent Kf X ∧ Submodule.span Kf (Set.range X) = dualWeyl Kf (m + 1) (m + 1) (nuOf lam) ∧
      (∀ i, π i ≤ ∑ a : Fin (m + 1) with a.val < r, lam a) ∧
      ∀ c : Kf, c ≠ 0 → Submodule.span O (Set.range fun i => c ^ π i • X i) =
        nablaLTw O Kf m lam (g * lb_D (m + 1) r c) := by
  classical
  set e : ℤ := lam (Fin.last m) with he
  obtain ⟨b, hb, hwt⟩ := lb_basis O (m + 1) (m + 1) (nuOf lam)
  obtain ⟨k1, k2⟩ := nablaLKBasis O Kf hinj (m + 1) (m + 1) (nuOf lam) b _ hb g hg
  set ρ : ℕ := (Finset.univ.filter fun a : Fin (m + 1) => a.val < r).card with hρ
  have hd : g.det ^ (-e) ≠ 0 := zpow_ne_zero _ hg.ne_zero
  set T : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf →ₗ[Kf] MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf :=
    LinearMap.lsmul Kf _ (g.det ^ (-e)) with hT
  have hTinj : Function.Injective T := fun x y hxy => smul_right_injective _ hd hxy
  refine ⟨fun i => T (rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i))),
    fun i => ((∑ a : Fin (m + 1) with a.val < r, rowWt i.1 a : ℕ) : ℤ) + ρ * e, ?_, ?_, ?_, ?_⟩
  · exact k1.map' T (LinearMap.ker_eq_bot.2 hTinj)
  · have : (Set.range fun i => T (rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i)))) =
        T '' (Set.range fun i => rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i))) := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, k2]
    have hT2 : T = (g.det ^ (-e)) • LinearMap.id := by
      ext x; simp [hT]
    rw [hT2, Submodule.map_smul _ _ _ hd, Submodule.map_id]
  · intro i
    have hle := hwt i r
    have h3 : (∑ a : Fin (m + 1) with a.val < r, lam a) =
        ((∑ t : Fin (m + 1) with t.val < r, nuOf lam t : ℕ) : ℤ) + ρ * e := by
      rw [hρ]
      push_cast
      rw [Finset.card_eq_sum_ones]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      have : 0 ≤ lam a - lam (Fin.last m) := sub_nonneg.2 (hlam (Fin.le_last a))
      simp only [nuOf, Int.toNat_of_nonneg this, he]
      ring
    rw [h3]
    have : ((∑ a : Fin (m + 1) with a.val < r, rowWt i.1 a : ℕ) : ℤ) ≤
        ((∑ t : Fin (m + 1) with t.val < r, nuOf lam t : ℕ) : ℤ) := by exact_mod_cast hle
    linarith
  · intro c hc
    set t : Fin (m + 1) → Kf := fun a => if a.val < r then c⁻¹ else 1 with ht
    have ht0 : ∀ a, t a ≠ 0 := by
      intro a
      simp only [ht]
      split_ifs
      · exact inv_ne_zero hc
      · exact one_ne_zero
    have hD : Submodule.span O (Set.range fun i => (∏ a, t a ^ rowWt i.1 a)⁻¹ •
        rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i))) =
        nablaL O Kf (m + 1) (m + 1) (fun t => (lam t - lam (Fin.last m)).toNat) (g * lb_D (m + 1) r c) :=
      (nablaLDiag O Kf hinj (m + 1) (m + 1) (nuOf lam) b _ hb g t hg ht0).2
    unfold nablaLTw
    rw [← hD, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    show c ^ (((∑ a : Fin (m + 1) with a.val < r, rowWt i.1 a : ℕ) : ℤ) + ρ * e) •
        (g.det ^ (-e) • rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i))) =
      (g * lb_D (m + 1) r c).det ^ (-e) • ((∏ a, t a ^ rowWt i.1 a)⁻¹ •
        rowAct Kf g⁻¹ (map (algebraMap O Kf) (b i)))
    rw [smul_smul, smul_smul]
    congr 1
    set π' : ℕ := ∑ a : Fin (m + 1) with a.val < r, rowWt i.1 a with hπ
    have h1 : (g * lb_D (m + 1) r c).det = g.det * (c⁻¹) ^ ρ := by
      rw [Matrix.det_mul, lb_D, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
    have h2 : ∏ a, t a ^ rowWt i.1 a = (c⁻¹) ^ π' := by
      rw [hπ, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro a _
      simp only [ht]
      split_ifs <;> simp
    have h5 : ((c⁻¹) ^ ρ) ^ (-e) = c ^ ((ρ : ℤ) * e) := by
      rw [inv_pow, inv_zpow, zpow_neg, inv_inv, ← zpow_natCast c ρ, ← zpow_mul]
    have h6 : ((c⁻¹) ^ π')⁻¹ = c ^ π' := by rw [inv_pow, inv_inv]
    rw [h1, h2, mul_zpow, h5, h6, zpow_add₀ hc, zpow_natCast]
    ring
end Formalism.L2.G.Model
