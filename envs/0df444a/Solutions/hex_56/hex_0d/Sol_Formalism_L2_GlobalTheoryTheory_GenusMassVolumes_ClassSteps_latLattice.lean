-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps.latLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:00.748543+00:00
-- url     : https://prove2.me/submissions/b08c82c2-a2e7-4391-b431-beae27e9b052

import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_08.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_AdelicBounds
import Definitions.hex_e4.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_LatticeClassesFiniteRefinement
import Definitions.hex_8a.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_PosDefOfDefiniteSignatureHolds
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Theorems.hex_c7.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ClassSteps_crd_smul_mem
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_21.hex_83.Thm_PI_UnitaryGroupMassFormula_UJClassFin_adelic_bounds
import Theorems.hex_2d.hex_07.Thm_PI_UnitaryGroupMassFormula_UJClassFin_fg_of_den
import Theorems.hex_43.hex_9c.Thm_PI_UnitaryGroupMassFormula_UJClassFin_mat_den
import Theorems.hex_b8.hex_2e.Thm_PI_UnitaryGroupMassFormula_UJClassFin_posDefOfDefiniteSignature_holds
import Theorems.hex_15.hex_6e.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crdBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
open NumberField PI.UJClassFin PI.UJClassMass PI.UnitaryGroupMassFormula.UJClassMass Formalism.HermitianLatticesTheory
open scoped TensorProduct ComplexOrder
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
    (σ : E →ₐ[F] E) (V : Type) [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] [FiniteDimensional E V]
    (h : V →ₗ⋆[E] V →ₗ[E] E) (M : ℕ) (b : Module.Basis (Fin M) E V) (L0 : Submodule (𝓞 E) V),
    (∀ a, σ a = star a) →
    (∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a)) →
    Submodule.IsLattice E L0 →
    (∀ τ : E →+* ℂ, HasSignature ((gramOf h b).map τ) M 0) →
    ∀ g : HA (AF F) σ (gramOf h b), ∃ N : Submodule (𝓞 E) V,
      (N : Set V) = latSet σ (gramOf h b) b L0 g ∧ Submodule.IsLattice E N := by
  intro F E _ _ _ _ _ _ σ V _ _ _ _ _ h M b L0 hσ hτ hL hsig g
  classical
  have hcrd := crdBounds F E V M b L0 hL
  obtain ⟨D, T, c0, hD, hT, hc0, hall⟩ :=
    PI.UnitaryGroupMassFormula.UJClassFin.adelic_bounds F E σ M (gramOf h b) (crdOf b L0) hσ hτ hsig hcrd.1 hcrd.2
  obtain ⟨-, ⟨k, hk0, hlow⟩, hint, -⟩ := hall g
  have hLs : ∀ r : 𝓞 E, ∀ x ∈ crdOf b L0, (r : E) • x ∈ crdOf b L0 := fun r x hx => crd_smul_mem b L0 r hx
  let Nc := lamSub σ (gramOf h b) (crdOf b L0) hLs g
  let e' : V ≃ₗ[𝓞 E] (Fin M → E) := b.equivFun.restrictScalars (𝓞 E)
  let N : Submodule (𝓞 E) V := Nc.comap e'.toLinearMap
  refine ⟨N, rfl, ?_, ?_⟩
  ·

    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have hPD := PI.UnitaryGroupMassFormula.UJClassFin.posDefOfDefiniteSignature_holds M _ (hsig τ)
    have hdet : (gramOf h b).det ≠ 0 := by
      intro h0
      have : ((gramOf h b).map τ).det = 0 := by
        rw [show (gramOf h b).map τ = τ.mapMatrix (gramOf h b) from rfl, ← RingHom.map_det, h0, map_zero]
      exact hPD.det_pos.ne' this
    have hu : IsUnit (gramOf h b).det := isUnit_iff_ne_zero.mpr hdet
    obtain ⟨d, hd0, hdint⟩ := PI.UnitaryGroupMassFormula.UJClassFin.mat_den (gramOf h b)⁻¹
    have hJy : ∀ y ∈ Nc, ∀ i, IsIntegral ℤ ((D : E) * (k : E) * ((gramOf h b).mulVec y) i) := by
      intro y hy i
      have h1 := hint _ (hlow i 1 isIntegral_one) y hy
      have e : PI.HermLatFin.herm (σ : E →+* E) (gramOf h b) (Pi.single i ((k : E) * 1)) y =
          (k : E) * ((gramOf h b).mulVec y) i := by
        unfold PI.HermLatFin.herm
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, mul_one, map_natCast, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e, ← mul_assoc] at h1
      exact h1
    have hy_eq : ∀ y : Fin M → E, y = ((gramOf h b)⁻¹).mulVec ((gramOf h b).mulVec y) := by
      intro y
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    have hfgc : Nc.FG := by
      refine PI.UnitaryGroupMassFormula.UJClassFin.fg_of_den Nc (d * D * k) (by positivity) fun y hy j => ?_
      have hyj : y j = ∑ i, (gramOf h b)⁻¹ j i * ((gramOf h b).mulVec y) i := by
        conv_lhs => rw [hy_eq y]
        rfl
      rw [hyj, Finset.mul_sum]
      refine IsIntegral.sum _ fun i _ => ?_
      have e : ((d * D * k : ℕ) : E) * ((gramOf h b)⁻¹ j i * ((gramOf h b).mulVec y) i) =
          ((d : E) * (gramOf h b)⁻¹ j i) * ((D : E) * (k : E) * ((gramOf h b).mulVec y) i) := by
        push_cast; ring
      rw [e]
      exact (hdint j i).mul (hJy y hy i)
    have hN : N = Nc.map e'.symm.toLinearMap := Submodule.comap_equiv_eq_map_symm e' Nc
    rw [hN]
    exact hfgc.map _
  ·
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hk : (k : E) ≠ 0 := by exact_mod_cast hk0.ne'
    have hmem : (k : E) • b i ∈ N := by
      show b.equivFun ((k : E) • b i) ∈ PI.UnitaryGroupMassFormula.UJClassFin.abelian₂ σ (gramOf h b) (crdOf b L0) g
      have e : b.equivFun ((k : E) • b i) = Pi.single i ((k : E) * 1) := by
        funext j
        rw [map_smul, Pi.smul_apply, Module.Basis.equivFun_apply, b.repr_self, Finsupp.single_apply,
          Pi.single_apply, smul_eq_mul]
        split_ifs <;> simp_all
      rw [e]
      exact hlow i 1 isIntegral_one
    have e2 : b i = (k : E)⁻¹ • ((k : E) • b i) := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassSteps
