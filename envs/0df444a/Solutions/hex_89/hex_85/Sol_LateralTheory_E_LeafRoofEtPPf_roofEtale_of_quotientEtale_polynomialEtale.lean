-- Prove2me | solution 1 for LateralTheory.E.LeafRoofEtPPf.roofEtale_of_quotientEtale_polynomialEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:53.242324+00:00
-- url     : https://prove2.me/submissions/5cd2798f-c472-44d2-a9eb-c0b236e7f7ca

import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Theorems.hex_36.hex_e3.Thm_LateralTheory_E_LeafRoofEtPPf_diag
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPPf
namespace LateralTheory.E.LeafRoofEtPPf
theorem _root_.solution (h1 : LeafQuotEt) (h2 : LeafPolyEt) : LateralTheory.E.LeafRoofEtPf.LeafRoofEtP := by
  intro d C B _ _ φ hφ
  letI : Algebra C B := (φ.comp MvPolynomial.C).toAlgebra
  haveI hD : Algebra.Etale C (B ⧸ varIdeal φ) := by
    rw [← RingHom.etale_algebraMap]; exact h1 d φ hφ
  let q : B ⊗[C] (B ⧸ varIdeal φ) →ₐ[C] (B ⧸ varIdeal φ) ⊗[C] (B ⧸ varIdeal φ) :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ C (varIdeal φ)) (AlgHom.id C _)
  let m : B ⊗[C] (B ⧸ varIdeal φ) →+* B ⧸ varIdeal φ := ((Algebra.TensorProduct.lmul' C).comp q).toRingHom
  let b : MvPolynomial (Fin d) (B ⧸ varIdeal φ) →+* B ⊗[C] (B ⧸ varIdeal φ) :=
    MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : (B ⧸ varIdeal φ) →ₐ[C] B ⊗[C] _).toRingHom
     (fun j => φ (MvPolynomial.X j) ⊗ₜ[C] (1 : B ⧸ varIdeal φ))
  obtain ⟨e0, hi, he0, hk0⟩ := diag (C := C) (D := B ⧸ varIdeal φ)
  have hq : Function.Surjective q :=
    Algebra.TensorProduct.map_surjective _ _ (Ideal.Quotient.mkₐ_surjective C _) (fun x => ⟨x, rfl⟩)
  obtain ⟨e, rfl⟩ := hq e0
  have hbX : ∀ j, b (MvPolynomial.X j) = φ (MvPolynomial.X j) ⊗ₜ[C] (1 : B ⧸ varIdeal φ) := fun j => by
    simp [b]
  have hker : RingHom.ker q = Ideal.span (Set.range fun j => b (MvPolynomial.X j)) := by
    have hk : RingHom.ker (Ideal.Quotient.mkₐ C (varIdeal φ)) =
        Ideal.span (Set.range fun j => φ (MvPolynomial.X j)) := by
      ext x; exact Ideal.Quotient.eq_zero_iff_mem
    rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective C _), hk, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp [hbX]
  have hmem : ∀ x, x ∈ Ideal.span (Set.range fun j => b (MvPolynomial.X j)) ↔ q x = 0 := fun x => by
    rw [← hker, RingHom.mem_ker]
  refine ⟨B ⊗[C] (B ⧸ varIdeal φ), inferInstance, algebraMap B _, b, m, e,
    RingHom.etale_algebraMap.mpr inferInstance, h2 d φ hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hbX]; rfl
  · ext x; simp [m, q]
  · apply MvPolynomial.ringHom_ext
    · intro r; simp [m, q, b]
    · intro j
      simp only [RingHom.comp_apply, hbX, MvPolynomial.constantCoeff_X]
      simp only [m, q, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_one, mul_one,
        Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  · exact he0
  · rw [hmem, map_sub, map_mul, hi.eq, sub_self]
  · intro x hx
    obtain ⟨r0, hr0⟩ := Ideal.mem_span_singleton'.mp (hk0 (q x) hx)
    obtain ⟨r, rfl⟩ := hq r0
    have : x - r * e ∈ Ideal.span (Set.range fun j => b (MvPolynomial.X j)) := by
      rw [hmem, map_sub, map_mul, hr0, sub_self]
    have h3 : x = (x - r * e) + r * e := by ring
    rw [h3]
    exact Ideal.add_mem _ (Ideal.mem_sup_left this)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
end LateralTheory.E.LeafRoofEtPPf
