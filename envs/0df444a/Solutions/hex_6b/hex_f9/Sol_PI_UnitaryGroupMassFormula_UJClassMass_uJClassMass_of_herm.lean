-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.uJClassMass_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:54:55.722828+00:00
-- url     : https://prove2.me/submissions/1f807db1-950d-44e7-8653-6c3296abf778

import Definitions.hex_5f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PPatchF
import Definitions.hex_1b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PLatStep
import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Theorems.hex_85.hex_96.Thm_PI_UnitaryGroupMassFormula_UJClassFin_approx
import Theorems.hex_70.hex_59.Thm_PI_UnitaryGroupMassFormula_UJClassFin_low_nat
import Theorems.hex_71.hex_fb.Thm_PI_UnitaryGroupMassFormula_UJClassFin_oh_inter
import Theorems.hex_8d.hex_04.Thm_PI_UnitaryGroupMassFormula_UJClassFin_tmul_mem_Oh
import Theorems.hex_79.hex_20.Thm_PI_UnitaryGroupMassFormula_UJClassFin_up_Oh
import Theorems.hex_e7.hex_06.Thm_PI_UnitaryGroupMassFormula_UJClassFin_up_nat
import Theorems.hex_15.hex_6e.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crdBounds
import Theorems.hex_5e.hex_07.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_add
import Theorems.hex_d6.hex_db.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_neg
import Theorems.hex_ae.hex_bb.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_smul
import Theorems.hex_72.hex_96.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_sum
import Theorems.hex_4f.hex_3a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_zero
import Theorems.hex_cd.hex_c5.Thm_PI_UnitaryGroupMassFormula_UJClassMass_latHat_Oh_smul
import Theorems.hex_f4.hex_0a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_latStep_of_parts
import Theorems.hex_a6.hex_a4.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsLat
import Theorems.hex_45.hex_57.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsLoc
import Theorems.hex_a2.hex_13.Thm_PI_UnitaryGroupMassFormula_UJClassMass_surjStep_of_herm
import Theorems.hex_89.hex_9a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_uJClassMass_of_open
import Theorems.hex_0a.hex_ec.Thm_PI_UnitaryGroupMassFormula_UJClassMass_vinc_Fsmul
import Theorems.hex_d8.hex_5e.Thm_PI_UnitaryGroupMassFormula_UJClassMass_vinc_add
import Theorems.hex_67.hex_76.Thm_PI_UnitaryGroupMassFormula_UJClassMass_vinc_mem
import Theorems.hex_5d.hex_ff.Thm_PI_UnitaryGroupMassFormula_UJClassMass_vinc_sub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct
namespace PI.UJClassFin
section Vol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Vol
end PI.UJClassFin
end
end
section
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct
namespace PI.UJClassFin
section Vol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Vol
end PI.UJClassFin
end
end
section
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct
namespace PI.UJClassFin
section Vol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Vol
end PI.UJClassFin
end
end
section
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence PI.UnitaryGroupMassFormula.UJClassFin
open scoped TensorProduct
noncomputable section
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem lsOne : LSOne := by
  intro F E _ _ _ _ _ _ σ V _ _ _ _ _ h M b L0 hσ hθ hτ hs hnd hL hsig
  set L := crdOf b L0 with hLdef
  obtain ⟨⟨c1, hc1, hup⟩, ⟨c2, hc2, hlow⟩⟩ := crdBounds F E V M b L0 hL
  obtain ⟨u, hu, hu'⟩ := up_nat L ⟨c1, hc1, hup⟩
  obtain ⟨k, hk, hk'⟩ := low_nat L ⟨c2, hc2, hlow⟩
  have hNpos : 0 < u * k := Nat.mul_pos hu hk

  have hNL : ∀ z : Fin M → E, vinc (F := F) z ∈ latHat F E L → (((u * k : ℕ) : F)) • z ∈ L := by
    intro z hz
    have hi : ∀ i, IsIntegral ℤ (u • z i) := by
      intro i
      apply oh_inter (F := F)
      have := up_Oh L hu' hz i
      simpa [vinc, map_nsmul] using this
    have e : (((u * k : ℕ) : F)) • z = ∑ i, Pi.single i ((k : F) • (u • z i)) := by
      funext j
      simp only [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, Nat.cast_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.cast_smul_eq_nsmul]
      rw [mul_comm, mul_smul]
      rw [Nat.cast_smul_eq_nsmul F, Nat.cast_smul_eq_nsmul F]
    rw [e]
    exact crd_sum b L0 _ _ fun i _ => hk' i _ (hi i)

  have hD : ∀ y ∈ latHat F E L, ∃ l ∈ L, ∃ y' ∈ latHat F E L, y = vinc (F := F) l + (u * k) • y' := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, x, hx, rfl⟩ := hy
      obtain ⟨e, o, ho, hae⟩ := approx (E := E) (u * k) hNpos (a ⊗ₜ[F] (1 : E))
      have he : IsIntegral ℤ e := by
        apply oh_inter (F := F)
        have : inclR (Af F) e = a ⊗ₜ[F] (1 : E) - (u * k) • o := by rw [hae]; abel
        rw [this]
        exact sub_mem (tmul_mem_Oh ha isIntegral_one) (AddSubgroup.nsmul_mem _ ho _)
      refine ⟨e • x, crd_smul b L0 he hx, o • vinc (F := F) x, latHat_Oh_smul b L0 ho (vinc_mem L hx), ?_⟩
      funext i
      have e1 : a ⊗ₜ[F] x i = (a ⊗ₜ[F] (1 : E)) * inclR (Af F) (x i) := by
        simp [inclR, Algebra.TensorProduct.tmul_mul_tmul]
      rw [e1, hae]
      simp only [vinc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, add_mul, smul_mul_assoc]
    | zero => exact ⟨0, crd_zero b L0, 0, zero_mem _, by funext i; simp [vinc]⟩
    | add y z _ _ h1 h2 =>
      obtain ⟨l, hl, y', hy', e1⟩ := h1
      obtain ⟨l', hl', z', hz', e2⟩ := h2
      refine ⟨l + l', crd_add b L0 hl hl', y' + z', add_mem hy' hz', ?_⟩
      rw [e1, e2, vinc_add, smul_add]; abel
    | neg y _ h1 =>
      obtain ⟨l, hl, y', hy', e1⟩ := h1
      refine ⟨-l, crd_neg b L0 hl, -y', neg_mem hy', ?_⟩
      rw [e1, smul_neg, neg_add]
      congr 1
      funext i; simp [vinc]
  ext x
  simp only [abelian₂, Set.mem_ofPred_eq, inv_one, finMat_one, Matrix.one_mulVec]
  constructor
  · intro hx
    obtain ⟨l, hl, y', hy', e⟩ := hD _ hx
    set z : Fin M → E := (((u * k : ℕ) : F))⁻¹ • (x - l) with hz
    have hNF : (((u * k : ℕ) : F)) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hvz : vinc (F := F) z = y' := by
      rw [hz, vinc_Fsmul, vinc_sub, e, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul F, smul_smul,
        inv_mul_cancel₀ hNF, one_smul]
    have h1 := hNL z (by rw [hvz]; exact hy')
    have h2 : (((u * k : ℕ) : F)) • z = x - l := by
      rw [hz, smul_smul, mul_inv_cancel₀ hNF, one_smul]
    rw [h2] at h1
    have := crd_add b L0 h1 hl
    simpa using this
  · intro hx
    exact vinc_mem L hx
end PI.UnitaryGroupMassFormula.UJClassMass
end
end
section
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem lattice_modification : LatStep := latStep_of_parts lsLat lsOne lsLoc
end PI.UnitaryGroupMassFormula.UJClassMass
end
section
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem surjStep_of_herm' (hH : HermApprox) : SurjStep := surjStep_of_herm hH lsOne
end PI.UnitaryGroupMassFormula.UJClassMass
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
theorem solution (hH : HermApprox) : PI.UJClassMass2.UJClassMass := by
  exact uJClassMass_of_open lattice_modification (surjStep_of_herm' hH)
