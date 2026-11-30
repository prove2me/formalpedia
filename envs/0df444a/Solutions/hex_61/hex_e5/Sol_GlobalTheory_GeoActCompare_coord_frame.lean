-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.coord_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:32.439792+00:00
-- url     : https://prove2.me/submissions/90aeb31a-d753-4fc9-a5c0-91b7132b8d7a

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_ba.hex_70.Thm_GlobalTheory_GeoActCompare_coord_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {O K R' R : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R'] [CommRing R]
    (j : K →+* R') (σ : R' →+* R) (hσ : Function.Bijective σ) (S : Subring R) (o : O →+* S)
    (ho : ∀ b, (o b : R) = σ (j (algebraMap O K b))) {n : ℕ} (β : GL (Fin n) R) (L : Set (Fin n → R'))
    (hL : ∀ z, z ∈ L ↔ ∀ i, (β⁻¹ : GL (Fin n) R).1.mulVec (fun a => σ (z a)) i ∈ S)
    (M : ℕ) (hM : (M : K) ≠ 0) (A : K → Prop) (hA : ∀ (b : O) (a : K), A a → A (algebraMap O K b * a))
    (t a₀ : K) (m : O) (ha₀ : A a₀) (h1 : (1 : K) = M * algebraMap O K m + t * a₀)
    (ht : ∀ a, A a → ∃ b : O, t * a = algebraMap O K b) (N : AddSubgroup (Fin n → R'))
    (hN : N = AddSubgroup.closure {w | ∃ a, A a ∧ ∃ z ∈ L, w = fun i => j a * z i})
    {La : Type} [AddCommGroup La] [Module O La] (ι : La →ₗ[O] (Fin n → K)) (hinj : Function.Injective ι)
    (hrat : ∀ v : Fin n → K, (fun i => j (v i)) ∈ N ↔ v ∈ LinearMap.range ι)
    (happ : ∀ z ∈ N, ∃ x ∈ LinearMap.range ι, ∃ w ∈ N, z = (fun i => j (x i)) + M • w)
    (hj : Function.Injective j) :
    ∃ ρ : La →+ (Fin n → S), (∀ (b : O) (a : La), ρ (b • a) = o b • ρ a) ∧
      (∀ s : Fin n → S, ∃ (a : La) (s' : Fin n → S), s = ρ a + M • s') ∧
      (∀ I J : Ideal O, I * J = Ideal.span {(M : O)} → ∀ a : La, (∀ i, ρ a i ∈ I.map o) →
        a ∈ I • (⊤ : Submodule O La)) ∧
      ∀ (κ : Matrix (Fin n) (Fin n) R') (y : Matrix (Fin n) (Fin n) S),
        κ.map σ = β.1 * y.map S.subtype * (β⁻¹ : GL (Fin n) R).1 → ∀ a a' : La,
        (∃ w ∈ N, κ *ᵥ (fun i => j (ι a i)) - (fun i => j (ι a' i)) = M • w) ↔
          ∃ s : Fin n → S, y *ᵥ ρ a - ρ a' = M • s := by
  let ψ : (Fin n → R') →+ (Fin n → R) :=
    { toFun := fun z => (β⁻¹ : GL (Fin n) R).1 *ᵥ (fun a => σ (z a))
      map_zero' := by
        have : (fun a => σ ((0 : Fin n → R') a)) = 0 := by funext a; simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun x y => by
        rw [← Matrix.mulVec_add]; congr 1; funext a; simp }
  have hψ : ∀ z, ψ z = (β⁻¹ : GL (Fin n) R).1 *ᵥ (fun a => σ (z a)) := fun _ => rfl
  have hψi : Function.Injective ψ := by
    intro x y h
    have := congrArg (β.1 *ᵥ ·) h
    simp only [hψ, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
    funext a
    exact hσ.1 (congrFun this a)
  have hψs : Function.Surjective ψ := by
    intro x
    choose z hz using fun a => hσ.2 ((β.1 *ᵥ x) a)
    refine ⟨z, ?_⟩
    rw [hψ, funext hz, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hψm : ∀ (c : R') (z : Fin n → R'), ψ (fun i => c * z i) = fun i => σ c * ψ z i := by
    intro c z
    have : (fun a => σ (c * z a)) = σ c • fun a => σ (z a) := by funext a; simp
    rw [hψ, this, Matrix.mulVec_smul]
    rfl
  have hgen : ∀ a, A a → ∀ s : Fin n → R, (∀ i, s i ∈ S) → (fun i => σ (j a) * s i) ∈ N.map ψ := by
    intro a ha s hs
    obtain ⟨z, rfl⟩ := hψs s
    rw [← hψm]
    refine AddSubgroup.mem_map_of_mem _ ?_
    rw [hN]
    exact AddSubgroup.subset_closure ⟨a, ha, z, (hL z).2 hs, rfl⟩
  have hind : ∀ (P : AddSubgroup (Fin n → R)),
      (∀ a, A a → ∀ s : Fin n → R, (∀ i, s i ∈ S) → (fun i => σ (j a) * s i) ∈ P) → N.map ψ ≤ P := by
    intro P hP
    rw [AddSubgroup.map_le_iff_le_comap, hN, AddSubgroup.closure_le]
    rintro _ ⟨a, ha, z, hz, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, hψm]
    exact hP a ha _ ((hL z).1 hz)
  let jv : (Fin n → K) →+ (Fin n → R') :=
    { toFun := fun v i => j (v i)
      map_zero' := by funext a; simp
      map_add' := fun x y => by funext a; simp }
  have hjv : ∀ v, jv v = fun i => j (v i) := fun _ => rfl
  let φ : La →+ (Fin n → R) := ψ.comp (jv.comp ι.toAddMonoidHom)
  have hφ : ∀ a, φ a = ψ (fun i => j (ι a i)) := fun _ => rfl
  have hMu : σ (j (M : K)⁻¹) * (M : R) = 1 := by
    rw [← map_natCast (σ.comp j), RingHom.comp_apply, ← map_mul, ← map_mul, inv_mul_cancel₀ hM, map_one, map_one]
  obtain ⟨ρ, r1, r2, r3, r4⟩ := coord_core S o M
    (fun x hx => by rw [← one_mul x, ← hMu, mul_assoc, ← nsmul_eq_mul, hx, mul_zero])
    (σ (j t)) (σ (j a₀)) m
    (by
      have := congrArg (σ.comp j) h1
      simpa [ho] using this)
    (N.map ψ)
    (fun w hw => by
      have := hind ((AddSubgroup.pi Set.univ fun _ => S.toAddSubgroup).comap
        (DistribMulAction.toAddMonoidHom (Fin n → R) (σ (j t)))) (fun a ha s hs i _ => by
          obtain ⟨b, hb⟩ := ht a ha
          show σ (j t) * (σ (j a) * s i) ∈ S
          rw [← mul_assoc, ← map_mul, ← map_mul, hb, ← ho]
          exact S.mul_mem (o b).2 (hs i)) hw
      exact fun i => this i trivial)
    (fun s => hgen a₀ ha₀ _ fun i => (s i).2)
    (fun b w hw => hind ((N.map ψ).comap (DistribMulAction.toAddMonoidHom (Fin n → R) (o b : R)))
      (fun a ha s hs => by
        have := hgen _ (hA b a ha) s hs
        show (fun i => (o b : R) * (σ (j a) * s i)) ∈ N.map ψ
        simpa only [map_mul, ho, mul_assoc] using this) hw)
    (fun y w hw => hind ((N.map ψ).comap (Matrix.mulVecLin (y.map S.subtype)).toAddMonoidHom)
      (fun a ha s hs => by
        have := hgen a ha (y.map S.subtype *ᵥ s) fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact S.sum_mem fun k _ => S.mul_mem (y i k).2 (hs k)
        show y.map S.subtype *ᵥ (σ (j a) • s) ∈ N.map ψ
        rw [Matrix.mulVec_smul]
        exact this) hw)
    φ
    (fun b a => by
      rw [hφ, hφ, ho, ← hψm]
      congr 1
      funext i
      rw [map_smul, Pi.smul_apply, Algebra.smul_def, map_mul])
    (hψi.comp (fun x y h => hinj (funext fun i => hj (congrFun h i))))
    (fun a => AddSubgroup.mem_map_of_mem _ ((hrat _).2 ⟨a, rfl⟩))
    (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨a, rfl⟩, w, hw, rfl⟩ := happ z hz
      exact ⟨a, _, AddSubgroup.mem_map_of_mem _ hw, by rw [map_add, map_nsmul, hφ]⟩)
    (by
      rintro a _ ⟨w, hw, rfl⟩ h
      rw [hφ, ← map_nsmul] at h
      have h2 := hψi h
      have h3 : (fun i => j (((M : K)⁻¹ • ι a) i)) = w := by
        funext i
        have := congrFun h2 i
        rw [Pi.smul_apply, nsmul_eq_mul] at this
        rw [Pi.smul_apply, smul_eq_mul, map_mul, this, ← mul_assoc, ← map_natCast j, ← map_mul,
          inv_mul_cancel₀ hM, map_one, one_mul]
      obtain ⟨a', ha'⟩ := (hrat _).1 (h3 ▸ hw)
      refine ⟨a', hinj ?_⟩
      rw [map_nsmul, ha', ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hM, one_smul])
  refine ⟨ρ, r1, r2, r3, fun κ y hκ a a' => ?_⟩
  rw [← r4]
  have he : ψ (κ *ᵥ (fun i => j (ι a i)) - fun i => j (ι a' i)) = y.map S.subtype *ᵥ φ a - φ a' := by
    rw [map_sub, hφ, hφ]
    congr 1
    have : (fun c => σ ((κ *ᵥ fun i => j (ι a i)) c)) = κ.map σ *ᵥ fun c => σ (j (ι a c)) := by
      funext c
      exact RingHom.map_mulVec σ κ _ c
    rw [hψ, hψ, this, hκ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨_, AddSubgroup.mem_map_of_mem _ hw, by rw [← he, h, map_nsmul]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, hψi (by rw [he, h, map_nsmul])⟩
end GlobalTheory.GeoActCompare
