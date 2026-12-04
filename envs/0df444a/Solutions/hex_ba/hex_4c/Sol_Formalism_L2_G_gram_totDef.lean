-- Prove2me | solution 1 for Formalism.L2.G.gram_totDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:03.802217+00:00
-- url     : https://prove2.me/submissions/03fd5aed-77f2-402f-b8b7-189043953cf7

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_94.hex_cb.Thm_Formalism_L2_G_gram_herm
import Theorems.hex_31.hex_63.Thm_Formalism_L2_G_sig_conj
import Theorems.hex_3b.hex_ea.Thm_Formalism_L2_G_exists_above
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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


section
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
private theorem star_dotProduct_Jpq_mulVec_eq_sub (p q : ℕ) (Z : Fin p ⊕ Fin q → ℂ) : star Z ⬝ᵥ (Jpq p q *ᵥ Z) =
    ∑ a, star (Z (Sum.inl a)) * Z (Sum.inl a) - ∑ b, star (Z (Sum.inr b)) * Z (Sum.inr b) := by
  rw [Jpq, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply,
    Pi.star_apply, Function.comp_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
end Formalism.L2.G
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.G
theorem _root_.solution (hc : CMData F E) (S : HSpace E) (hs : S.SigOK) (hd : S.IsDefinite) : IsTotDef hc.sig S.gram := by
  classical
  unfold IsTotDef
  refine ⟨hc.totReal, fun ι => ?_⟩
  unfold IsDefiniteAt
  obtain ⟨τ, hτ⟩ := exists_above hc ι
  have hJ : ∀ i j, star (S.gram i j) = S.gram j i := fun i j => by
    have hH := gram_herm hc S
    exact congrFun (congrFun hH j) i
  have hfix : ∀ x : Fin S.rank → E,
      star (hform (hc.sig : E →+* E) S.gram x x) = hform (hc.sig : E →+* E) S.gram x x := by
    intro x
    show star (∑ i, ∑ j, star (x i) * S.gram i j * x j) = ∑ i, ∑ j, star (x i) * S.gram i j * x j
    simp only [star_sum, star_mul', star_star, hJ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hσ : ∀ z : E, τ ((hc.sig : E →+* E) z) = star (τ z) := fun z => RingHom.congr_fun (sig_conj hc τ) z
  have hτform : ∀ x : Fin S.rank → E, τ (hform (hc.sig : E →+* E) S.gram x x) =
      star (fun i => τ (x i)) ⬝ᵥ ((S.gram.map τ) *ᵥ (fun i => τ (x i))) := by
    intro x
    simp only [hform, map_sum, map_mul, hσ, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _))
  have hre : ∀ (p q : ℕ) (e : Fin S.rank ≃ Fin p ⊕ Fin q) (y : Fin S.rank → ℂ),
      star y ⬝ᵥ ((S.gram.map τ) *ᵥ y) =
        star (y ∘ e.symm) ⬝ᵥ (((S.gram.map τ).reindex e e) *ᵥ (y ∘ e.symm)) := by
    intro p q e y
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Pi.star_apply,
      Function.comp_apply]
    symm
    exact Fintype.sum_equiv e.symm _ _ (fun k => by
      congr 1
      exact Fintype.sum_equiv e.symm _ _ (fun l => rfl))
  have hconj : ∀ (p q : ℕ), HasSignature (S.gram.map τ) p q → ∀ y : Fin S.rank → ℂ, y ≠ 0 →
      ∃ Z : Fin p ⊕ Fin q → ℂ, Z ≠ 0 ∧ star y ⬝ᵥ ((S.gram.map τ) *ᵥ y) = star Z ⬝ᵥ (Jpq p q *ᵥ Z) := by
    intro p q hS y hy
    obtain ⟨e, P, hP⟩ := hS
    have hw : (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *ᵥ
        ((↑P⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *ᵥ (y ∘ e.symm)) = y ∘ e.symm := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    have hcT : cT (starRingEnd ℂ) (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
        (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ := by
      ext i j
      rfl
    refine ⟨(↑P⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *ᵥ (y ∘ e.symm), ?_, ?_⟩
    · intro h0
      apply hy
      funext i
      have h1 := congrFun hw (e i)
      rw [h0, Matrix.mulVec_zero] at h1
      simpa using h1.symm
    · rw [hre p q e y]
      generalize (↑P⁻¹ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *ᵥ (y ∘ e.symm) = z at hw ⊢
      rw [← hw, ← hP, hcT, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hJpq : ∀ (p q : ℕ) (Z : Fin p ⊕ Fin q → ℂ), star Z ⬝ᵥ (Jpq p q *ᵥ Z) =
      ∑ a, star (Z (Sum.inl a)) * Z (Sum.inl a) - ∑ b, star (Z (Sum.inr b)) * Z (Sum.inr b) :=
    fun p q Z => star_dotProduct_Jpq_mulVec_eq_sub p q Z
  have hpos : ∀ {m : ℕ} (u : Fin m → ℂ), u ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∑ a, star (u a) * u a = (r : ℂ) := by
    intro m u hu
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    refine ⟨∑ b, Complex.normSq (u b), Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Complex.normSq_pos.mpr ha⟩, ?_⟩
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
    try rfl
  have hval : ∀ x : Fin S.rank → E, ∃ a : F, algebraMap F E a = hform (hc.sig : E →+* E) S.gram x x ∧
      ((ι a : ℝ) : ℂ) = star (fun i => τ (x i)) ⬝ᵥ ((S.gram.map τ) *ᵥ (fun i => τ (x i))) := by
    intro x
    obtain ⟨a, ha⟩ := RingHom.mem_range.mp ((hc.fixed _).1 (hfix x))
    refine ⟨a, ha, ?_⟩
    rw [← hτform x, ← ha]
    have h2 := RingHom.congr_fun hτ a
    simp only [RingHom.comp_apply] at h2
    rw [h2]
    first
      | rfl
      | simp
  have hyne : ∀ x : Fin S.rank → E, x ≠ 0 → (fun i => τ (x i)) ≠ 0 := by
    intro x hx hy
    apply hx
    funext i
    exact (map_eq_zero τ).mp (congrFun hy i)
  rcases hd τ with hsig | hsig
  · left
    intro x hx
    obtain ⟨a, ha, hι⟩ := hval x
    refine ⟨a, ha, ?_⟩
    have hS : HasSignature (S.gram.map τ) S.rank 0 := by
      have h := hs τ
      rw [hsig] at h
      exact h
    obtain ⟨Z, hZ, hZeq⟩ := hconj _ _ hS _ (hyne x hx)
    rw [hZeq, hJpq] at hι
    have hu : (fun b => Z (Sum.inl b)) ≠ 0 := by
      intro hu
      apply hZ
      funext k
      rcases k with b | b
      · exact congrFun hu b
      · exact b.elim0
    obtain ⟨r, hr, hrr⟩ := hpos _ hu
    have h3 : ((ι a : ℝ) : ℂ) = (r : ℂ) := by
      rw [hι, ← hrr]
      simp
    have h4 := Complex.ofReal_injective h3
    linarith
  · right
    intro x hx
    obtain ⟨a, ha, hι⟩ := hval x
    refine ⟨a, ha, ?_⟩
    have hS : HasSignature (S.gram.map τ) 0 S.rank := by
      have h := hs τ
      rw [hsig] at h
      exact h
    obtain ⟨Z, hZ, hZeq⟩ := hconj _ _ hS _ (hyne x hx)
    rw [hZeq, hJpq] at hι
    have hu : (fun b => Z (Sum.inr b)) ≠ 0 := by
      intro hu
      apply hZ
      funext k
      rcases k with b | b
      · exact b.elim0
      · exact congrFun hu b
    obtain ⟨r, hr, hrr⟩ := hpos _ hu
    have h3 : ((ι a : ℝ) : ℂ) = ((-r : ℝ) : ℂ) := by
      rw [hι, Complex.ofReal_neg, ← hrr]
      simp
    have h4 := Complex.ofReal_injective h3
    linarith
end Formalism.L2.G
