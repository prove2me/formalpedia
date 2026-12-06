-- Prove2me | solution 1 for GlobalTheory.WeilSchrodingerSkew.skew_to_herm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:25:51.141677+00:00
-- url     : https://prove2.me/submissions/4954ed20-8a8f-405d-8baa-30c7000cc78c

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Theorems.hex_1c.hex_68.Thm_Formalism_IndefR_Datum_Brg_star_purely_imaginary_eq_neg
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
import Theorems.hex_46.hex_22.Thm_GlobalTheory_WeilSchrodingerHerm_mem_one_iff
import Theorems.hex_ea.hex_16.Thm_GlobalTheory_WeilSchrodingerHerm_sesq_apply
import Theorems.hex_b3.hex_0d.Thm_GlobalTheory_WeilSchrodingerSkew_det_J_ne_zero_skew
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_WeilSchrodingerSkew_herm_eq
import Theorems.hex_f7.hex_31.Thm_GlobalTheory_WeilSchrodingerSkew_herm_smul
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_WeilSchrodingerSkew_herm_swap
import Theorems.hex_bb.hex_f8.Thm_GlobalTheory_WeilSchrodingerSkew_latQ_isLattice
import Theorems.hex_84.hex_b2.Thm_GlobalTheory_WeilSchrodingerSkew_localLattice_isLattice
import Theorems.hex_9d.hex_22.Thm_GlobalTheory_WeilSchrodingerSkew_mem_Dinv_iff
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_WeilSchrodingerSkew_psi_mem_iff
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_WeilSchrodingerSkew_sesq_psi
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_cc
import Theorems.hex_cb.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_localLattice_form_integral
import Theorems.hex_1b.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_dual_localLattice_of_forall
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
variable (B : Base D.host.F D.host.E) {d : ℕ} (Y : Spc D.host.F D.host.E d) {r s : ℕ}
theorem solution (hY : Y.IsSkew D.sp.cm.sig B r s) :
    IsUnit Y.J.det ∧ ∃ L : Submodule (𝓞 D.host.E) (Fin d → D.host.E), L.IsLattice D.host.E ∧
      (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).IsSymm ∧
      (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)).Nondegenerate ∧
      Formalism.HermitianLatticesTheory.IsUnimodular (GlobalTheory.WeilSchrodinger.sesq D (-D.host.xi0 • Y.J⁻¹)) L := by
  have hP : FactPrincipalDatum := Formalism.IndefR.Fin.factPrincipalDatum
  have hξ : D.host.xi0 ≠ 0 := Formalism.L2.Pj.cmHost_imaginaryGenerator_ne_zero hP D
  have hsξ : star D.host.xi0 = -D.host.xi0 := Formalism.IndefR.Datum.Brg.star_purely_imaginary_eq_neg
  have hdet : Y.J.det ≠ 0 := det_J_ne_zero_skew D B Y hY
  have hu : IsUnit Y.J.det := isUnit_iff_ne_zero.2 hdet
  have hsk : ∀ i j, star (Y.J j i) = -Y.J i j := fun i j => hY.skew i j
  have hJ : Y.Jᴴ = -Y.J := Matrix.ext fun i j => by
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    exact hsk i j
  refine ⟨hu, ?_⟩
  set ξ := D.host.xi0 with hξdef
  set G : Matrix (Fin d) (Fin d) D.host.E := -ξ • Y.J⁻¹ with hGdef
  set G' : Matrix (Fin d) (Fin d) D.host.E := ξ⁻¹ • Y.J with hG'def
  set M : Matrix (Fin d) (Fin d) D.host.E := (-ξ⁻¹) • Y.J with hMdef
  have hMN : M * G = 1 := by
    rw [hMdef, hGdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hu, neg_mul_neg,
      inv_mul_cancel₀ hξ, one_smul]
  have hNM : G * M = 1 := by
    rw [hMdef, hGdef, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hu, neg_mul_neg,
      mul_inv_cancel₀ hξ, one_smul]
  have hJinv : (Y.Jᴴ)⁻¹ = -Y.J⁻¹ := by
    rw [hJ]
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hu]
  have hGh : Gᴴ = G := by
    rw [hGdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_nonsing_inv, hJinv, star_neg, hsξ, neg_neg, smul_neg,
      neg_smul]
  have hsG : ∀ i j, star (G i j) = G j i := fun i j => by
    have := congrFun (congrFun hGh j) i
    rwa [Matrix.conjTranspose_apply] at this
  have hsG' : ∀ i j, star (G' i j) = G' j i := fun i j => by
    rw [hG'def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', star_inv₀, hsξ]
    have e : star (Y.J i j) = -Y.J j i := hsk j i
    rw [e, inv_neg, neg_mul_neg]
  have hMh : Mᴴ = -(ξ⁻¹ • Y.J) := by
    rw [hMdef, Matrix.conjTranspose_smul, hJ, star_neg, star_inv₀, hsξ, inv_neg, neg_neg, smul_neg]
  have hM : Mᴴ * G * M = -G' := by
    rw [hMh, hGdef, hMdef, hG'def]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [neg_mul_neg, inv_mul_cancel₀ hξ, one_smul]
  have hkey : ∀ a b : Fin d → D.host.E,
      GlobalTheory.WeilSchrodinger.sesq D G (M *ᵥ star b) (M *ᵥ star a) = -ReciprocityTheory.ChartRestriction.G.FD.herm G' b a := by
    intro a b
    rw [sesq_psi, hM, Matrix.neg_mulVec, dotProduct_neg, herm_eq]
  have hF : ∀ y, y ∈ Y.L ↔ ∀ z ∈ Y.L, ξ * ReciprocityTheory.ChartRestriction.G.FD.herm G' y z ∈ Dinv D := by
    intro y
    rw [hY.dual y]
    refine forall₂_congr fun z _ => ?_
    rw [hG'def, herm_smul, ← mul_assoc, mul_inv_cancel₀ hξ, one_mul, mem_Dinv_iff]
  have hdetG : G.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨latQ D G (lattice₂ D Y.L), latQ_isLattice D hMN hNM _ (localLattice_isLattice D hP Y.L hY.lat), ?_, ?_, ?_⟩
  ·
    refine ⟨fun x y => ?_⟩
    simp only [GlobalTheory.WeilSchrodingerHerm.sesq_apply, starRingEnd_apply, dotProduct, Matrix.mulVec, star_sum, star_mul',
      star_star, Pi.star_apply, hsG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ·
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h1 : star x ᵥ* G = 0 := by
        refine dotProduct_eq_zero _ fun v => ?_
        rw [← Matrix.dotProduct_mulVec, ← GlobalTheory.WeilSchrodingerHerm.sesq_apply]
        exact hx v
      have h2 : star x = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdetG h1
      simpa using congrArg star h2
    · have h1 : G *ᵥ y = 0 := by
        refine dotProduct_eq_zero _ fun v => ?_
        rw [dotProduct_comm]
        have := hy (star v)
        rwa [GlobalTheory.WeilSchrodingerHerm.sesq_apply, star_star] at this
      exact Matrix.eq_zero_of_mulVec_eq_zero hdetG h1
  ·
    show Formalism.E.hdual _ _ = _
    have hback : ∀ x : Fin d → D.host.E, M *ᵥ star (star (G *ᵥ x)) = x := fun x => by
      rw [star_star, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    ext x
    simp only [Formalism.E.hdual, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      GlobalTheory.WeilSchrodingerHerm.mem_one_iff]
    obtain ⟨a, rfl⟩ : ∃ a, x = M *ᵥ star a := ⟨star (G *ᵥ x), (hback x).symm⟩
    rw [psi_mem_iff D hNM]
    constructor
    · intro h
      apply mem_dual_localLattice_of_forall hP G' Y.L hF
      intro b hb
      have h1 := h _ ((psi_mem_iff D hNM b).2 hb)
      rw [hkey] at h1
      have h2 : IsIntegral ℤ (ReciprocityTheory.ChartRestriction.G.FD.herm G' b a) := by simpa using h1.neg
      rw [herm_swap D G' hsG' b a]
      exact int_cc D h2
    · intro ha y hy
      obtain ⟨b, rfl⟩ : ∃ b, y = M *ᵥ star b := ⟨star (G *ᵥ y), (hback y).symm⟩
      rw [psi_mem_iff D hNM] at hy
      rw [hkey]
      exact (localLattice_form_integral hP G' Y.L hF hy ha).neg
