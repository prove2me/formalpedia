-- Prove2me | solution 1 for GlobalTheory.LevDet.det_sub_mem_completedIdeal_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:31:09.23716+00:00
-- url     : https://prove2.me/submissions/9c92e4e2-9901-4d3c-876c-9a2b3341eaf7

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
import Theorems.hex_9e.hex_71.Thm_GlobalTheory_LevDet_det_quot_eq
import Theorems.hex_da.hex_ec.Thm_GlobalTheory_LevDet_det_sub_det_mem
import Theorems.hex_27.hex_ec.Thm_GlobalTheory_LevDet_exists_gen_mod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f1.hex_2e.Thm_GlobalTheory_AdLat_adCoord_smul
import Theorems.hex_2a.hex_1f.Thm_GlobalTheory_AdLat_adCoord_sum
import Theorems.hex_dc.hex_db.Thm_GlobalTheory_AdLat_adCoord_tmul
import Theorems.hex_d2.hex_44.Thm_GlobalTheory_AdLat_adelicCompletion_fractionalIdeal_properties
import Theorems.hex_20.hex_0e.Thm_GlobalTheory_AdLat_det_mem_adelicCompletionOfElementSet
import Theorems.hex_99.hex_5e.Thm_GlobalTheory_AdLat_mem_adelicCompletion_mul_inv_fractionalIdeal
import Theorems.hex_43.hex_41.Thm_GlobalTheory_AdLat_mem_hat_pseudoBasis_iff
import Theorems.hex_bd.hex_cf.Thm_GlobalTheory_AdLat_one_tmul_mem_adelicCompletionOfElementSet
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_exists_pseudoBasis_adapted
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
open NumberField
open GlobalTheory GlobalTheory.LevDet
open IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.LevDet
theorem _root_.solution (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
    (ι : M →ₗ[𝓞 E] (Fin n → E)) (hinj : Function.Injective ι) (hr : LinearMap.range ι = L)
    (γ : (M ⧸ I • (⊤ : Submodule (𝓞 E) M)) ≃ₗ[𝓞 E] (M ⧸ I • (⊤ : Submodule (𝓞 E) M))) (f : M →ₗ[𝓞 E] M)
    (hf : ∀ v, (I • (⊤ : Submodule (𝓞 E) M)).mkQ (f v) = γ ((I • (⊤ : Submodule (𝓞 E) M)).mkQ v))
    (G : Matrix (Fin n) (Fin n) (RA F E))
    (h : ∀ a : M, G *ᵥ fv F (ι a) - fv F (ι (f a)) ∈ AddSubgroup.closure
      {u | ∃ b ∈ I, ∃ z ∈ hat F (L : Set (Fin n → E)),
        u = fun i => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) * z i})
    (u : 𝓞 E) (hu : Ideal.Quotient.mk I u =
      ((LinearEquiv.det (γ.extendScalarsOfSurjective (S := 𝓞 E ⧸ I) Ideal.Quotient.mk_surjective) :
        (𝓞 E ⧸ I)ˣ) : 𝓞 E ⧸ I)) :
    G.det - (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (u : E) ∈
      hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by
  classical
  obtain ⟨-, e, cI, hc, hL, -⟩ := GlobalTheory.exists_pseudoBasis_adapted E n L ⊤ hfg hsp
  choose x hx t ht m hm htx using fun i => exists_gen_mod I hI (cI i) (hc i)
  have hmul := (adelicCompletion_fractionalIdeal_properties F E).1
  have hιL : ∀ v, ι v ∈ L := fun v => hr ▸ LinearMap.mem_range_self ι v
  have hsingle : ∀ j, ∀ y ∈ cI j, ∃ v, ι v = y • e j := by
    intro j y hy
    have : y • e j ∈ L := by
      refine (hL _).2 fun c => ?_
      by_cases hcj : j = c
      · subst hcj
        simpa using hy
      · simpa [hcj] using FractionalIdeal.zero_mem (cI c)
    rwa [← hr] at this
  choose a ha using fun j => hsingle j (x j) (hx j)
  have hint : ∀ v i, ∃ r : 𝓞 E, (r : E) = t i * e.repr (ι v) i := by
    intro v i
    have := FractionalIdeal.mul_mem_mul (ht i) ((hL _).1 (hιL v) i)
    rw [inv_mul_cancel₀ (hc i)] at this
    exact (FractionalIdeal.mem_one_iff _).1 this
  choose φ0 hφ0 using hint
  let φ : M →ₗ[𝓞 E] (Fin n → 𝓞 E) :=
    { toFun := φ0
      map_add' := fun v w => by
        funext i
        apply RingOfIntegers.coe_injective
        have := hφ0 (v + w) i
        rw [map_add, map_add, Finsupp.add_apply, mul_add, ← hφ0, ← hφ0] at this
        simpa using this
      map_smul' := fun r v => by
        funext i
        apply RingOfIntegers.coe_injective
        have := hφ0 (r • v) i
        rw [map_smul, ← algebraMap_smul E r (ι v), map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm,
          ← hφ0] at this
        simpa using this }
  have hφ : ∀ v i, ((φ v i : 𝓞 E) : E) = t i * e.repr (ι v) i := hφ0
  have h1 : ∀ i j, φ (a j) i - (if i = j then 1 else 0) ∈ I := by
    intro i j
    have h3 := hφ (a j) i
    rw [ha] at h3
    by_cases hij : i = j
    · subst hij
      have : φ (a i) i - 1 = - m i := by
        apply RingOfIntegers.coe_injective
        simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, htx] at h3
        simp only [map_sub, map_neg, map_one]
        rw [show algebraMap (𝓞 E) E (φ (a i) i) = _ from h3]
        ring
      rw [if_pos rfl, this]
      exact I.neg_mem (hm i)
    · have : φ (a j) i = 0 := by
        apply RingOfIntegers.coe_injective
        rw [show algebraMap (𝓞 E) E (φ (a j) i) = _ from h3]
        simp [hij]
      simp [hij, this]
  have h2 : ∀ v, (∑ i, φ v i • a i) - v ∈ I • (⊤ : Submodule (𝓞 E) M) := by
    intro v
    choose w hw using fun j => hsingle j _ ((hL _).1 (hιL v) j)
    have : (∑ i, φ v i • a i) - v = - ∑ i, m i • w i := by
      apply hinj
      rw [map_sub, map_neg, map_sum, map_sum]
      conv_lhs => rw [← e.sum_repr (ι v)]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, ha, hw, ← algebraMap_smul E (φ v i), ← algebraMap_smul E (m i), smul_smul, smul_smul,
        ← sub_smul, ← neg_smul]
      congr 1
      rw [show algebraMap (𝓞 E) E (φ v i) = _ from hφ v i]
      have := htx i
      change _ = 1 - algebraMap (𝓞 E) E (m i) at this
      linear_combination (e.repr (ι v) i) * this
    rw [this]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hm i) trivial)
  have hdet := det_quot_eq I a φ h1 h2 γ f hf
  rw [← hu, Ideal.Quotient.eq] at hdet
  set C : Matrix (Fin n) (Fin n) (𝓞 E) := Matrix.of fun i j => φ (f (a j)) i with hC
  let P : Matrix (Fin n) (Fin n) (RA F E) := Matrix.of fun i a => fv F (e a) i
  let Q : Matrix (Fin n) (Fin n) (RA F E) := Matrix.of fun b i =>
    (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ e.repr (Pi.single i 1) b
  have hP : ∀ w : Fin n → RA F E, P *ᵥ w = ∑ a, w a • fv F (e a) := by
    intro w
    funext i
    simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hQ : ∀ w b, (Q *ᵥ w) b = adCoord F e b w := by
    intro w b
    change ∑ i : Fin n, _ = ∑ i : Fin n, _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQP : Q * P = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    funext b
    rw [← Matrix.mulVec_mulVec, hQ, hP, adCoord_sum, Matrix.one_mulVec]
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have key : ∀ z ∈ hat F (L : Set (Fin n → E)), ∀ i, adCoord F e i z ∈ hat1 F (cI i : Set E) := by
    intro z hz i
    rw [← hQ]
    refine (mem_hat_pseudoBasis_iff F E n L e cI hL _).1 ?_ i
    rwa [← hP, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  let k : Matrix (Fin n) (Fin n) (RA F E) := Q * G * P
  have hkdet : k.det = G.det := by
    have : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
    simp only [k, Matrix.det_mul]
    linear_combination G.det * this
  have hk1 : ∀ i j (y : E), k i j * ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] y) =
      adCoord F e i (G *ᵥ fv F (y • e j)) := by
    intro i j y
    have h5 : fv F (y • e j) = P *ᵥ (Pi.single j ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] y)) := by
      rw [Matrix.mulVec_single]
      funext b
      simp [P, fv, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    rw [← hQ, h5, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rfl
  have hcong : ∀ v i, adCoord F e i (G *ᵥ fv F (ι v)) - (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (e.repr (ι (f v)) i) ∈
      hat1 F (((I : FractionalIdeal (𝓞 E)⁰ E) * cI i : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by
    intro v i
    rw [← adCoord_tmul, ← map_sub]
    have h5 := h v
    change adCoord F e i (G *ᵥ fv F (ι v) - fv F (ι (f v))) ∈ _
    generalize G *ᵥ fv F (ι v) - fv F (ι (f v)) = w at h5
    induction h5 using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨b, hb, z, hz, rfl⟩ := hw
      change adCoord F e i (((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) • z) ∈ _
      rw [adCoord_smul]
      exact hmul _ _ _ (one_tmul_mem_adelicCompletionOfElementSet F (FractionalIdeal.mem_coeIdeal_of_mem _ hb)) _ (key z hz i)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  have hmono : ∀ {A B : FractionalIdeal (𝓞 E)⁰ E}, A ≤ B → ∀ {z : RA F E}, z ∈ hat1 F (A : Set E) →
      z ∈ hat1 F (B : Set E) := by
    intro A B hAB z hz
    refine AddSubgroup.closure_mono ?_ hz
    rintro _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, y, hAB hy, rfl⟩
  have hk : ∀ i j, k i j ∈ hat1 F ((cI i * (cI j)⁻¹ : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by
    intro i j
    refine mem_adelicCompletion_mul_inv_fractionalIdeal F _ _ _ (hc j) fun y hy => ?_
    obtain ⟨v, hv⟩ := hsingle j y hy
    rw [hk1, ← hv]
    have hle : (I : FractionalIdeal (𝓞 E)⁰ E) * cI i ≤ cI i := by
      calc (I : FractionalIdeal (𝓞 E)⁰ E) * cI i ≤ 1 * cI i := by
            gcongr; exact FractionalIdeal.coeIdeal_le_one
        _ = cI i := one_mul _
    have := add_mem (hmono hle (hcong v i)) (one_tmul_mem_adelicCompletionOfElementSet F ((hL _).1 (hιL (f v)) i))
    rwa [sub_add_cancel] at this
  have hd : G.det ∈ hat1 F ((1 : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by
    have := det_mem_adelicCompletionOfElementSet F cI (fun j => (cI j)⁻¹) k hk
    rwa [← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hc i),
      hkdet] at this
  let ρ : E →+* RA F E := (Algebra.TensorProduct.includeRight (R := F) (A := FiniteAdeleRing (𝓞 F) F) (B := E)).toRingHom
  have hρ : ∀ y, ρ y = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] y := fun _ => rfl
  let ρ' : 𝓞 E →+* RA F E := ρ.comp (algebraMap (𝓞 E) E)
  have hρI : ∀ b ∈ I, ρ' b ∈ hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E) := fun b hb =>
    one_tmul_mem_adelicCompletionOfElementSet F (FractionalIdeal.mem_coeIdeal_of_mem _ hb)
  have hρ1 : ∀ b, ρ' b ∈ hat1 F ((1 : FractionalIdeal (𝓞 E)⁰ E) : Set E) := fun b =>
    one_tmul_mem_adelicCompletionOfElementSet F ((FractionalIdeal.mem_one_iff _).2 ⟨b, rfl⟩)
  let k' : Matrix (Fin n) (Fin n) (RA F E) := Matrix.of fun i j => ρ (t i) * (Matrix.of fun i j => ρ (x j) * k i j) i j
  have hk'det : k'.det = ρ' (∏ i, (1 - m i)) * G.det := by
    rw [Matrix.det_mul_column, Matrix.det_mul_row, hkdet, ← mul_assoc, ← Finset.prod_mul_distrib, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_mul, htx]
    simp [ρ']
  have hk'C : ∀ i j, k' i j - (ρ'.mapMatrix C) i j ∈ hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by
    intro i j
    have h5 := hmul _ _ _ (one_tmul_mem_adelicCompletionOfElementSet F (ht i)) _ (hcong (a j) i)
    rw [mul_left_comm, inv_mul_cancel₀ (hc i), mul_one, ha, ← hk1, ← hρ, ← hρ, ← hρ, mul_sub, ← map_mul,
      ← hφ, mul_comm (k i j)] at h5
    exact h5
  have hS1 : ∀ x ∈ hat1 F ((1 : FractionalIdeal (𝓞 E)⁰ E) : Set E),
      ∀ y ∈ hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E),
        x * y ∈ hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E) := fun x hx y hy => by
    simpa using hmul _ _ x hx y hy
  have h6 := det_sub_det_mem _ _ (by simpa using hρ1 1)
    (fun x hx y hy => by simpa using hmul _ _ x hx y hy) hS1 k' (ρ'.mapMatrix C)
    (fun i j => by
      have := add_mem (hmono FractionalIdeal.coeIdeal_le_one (hk'C i j)) (hρ1 (C i j))
      rwa [show (ρ'.mapMatrix C) i j = ρ' (C i j) from rfl, sub_add_cancel] at this)
    (fun i j => hρ1 (C i j)) hk'C
  rw [hk'det, ← RingHom.map_det] at h6
  have h7 : (∏ i, (1 - m i)) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_prod, map_one]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (hm i), sub_zero]
  have h8 := sub_mem (sub_mem h6 (hS1 _ hd _ (hρI _ h7))) (hρI _ hdet)
  convert h8 using 1
  rw [map_sub, map_sub, map_one, show (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (u : E) = ρ' u from rfl]
  ring
end GlobalTheory.LevDet
