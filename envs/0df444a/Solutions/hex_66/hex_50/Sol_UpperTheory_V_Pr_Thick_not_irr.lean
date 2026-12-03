-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.not_irr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:05:33.675706+00:00
-- url     : https://prove2.me/submissions/b965e4ec-cd6e-40ea-a723-2e691b05a161

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_41.hex_be.Thm_UpperTheory_V_Pr_Thick_chi_ofRep
import Theorems.hex_39.hex_3d.Thm_UpperTheory_V_Pr_Thick_charpoly_th
import Theorems.hex_de.hex_37.Thm_UpperTheory_V_Pr_Thick_root_row
import Theorems.hex_b0.hex_54.Thm_UpperTheory_V_Pr_Thick_th_row
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
namespace UpperTheory.V.Pr.Thick
section Th
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
end Th
section Field
variable {κ K G : Type} [Field κ] [Field K] [Group G]
private theorem repAlg_surjective_of_matIrr_fin_three {κ G : Type} [Field κ] [IsAlgClosed κ] [Group G]
    (ρ : G →* Matrix (Fin 3) (Fin 3) κ) (h : MatIrr ⊤ ρ) : Function.Surjective (GDet.repAlg ρ κ) := by
  classical
  let α : MonoidAlgebra κ G →ₐ[κ] Module.End κ (Fin 3 → κ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) κ ≃ₐ[κ] _).toAlgHom.comp (GDet.repAlg ρ κ)
  letI : Module (MonoidAlgebra κ G) (Fin 3 → κ) := Module.compHom (Fin 3 → κ) α.toRingHom
  have hsm : ∀ (r : MonoidAlgebra κ G) (v : Fin 3 → κ), r • v = GDet.repAlg ρ κ r *ᵥ v :=
    fun r v => rfl
  haveI : IsScalarTower κ (MonoidAlgebra κ G) (Fin 3 → κ) := by
    refine ⟨fun c r v => ?_⟩
    simp only [hsm, map_smul, Matrix.smul_mulVec]
  haveI : Nontrivial (Submodule (MonoidAlgebra κ G) (Fin 3 → κ)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro he
    have hm : (Pi.single 0 1 : Fin 3 → κ) ∈ (⊥ : Submodule (MonoidAlgebra κ G) (Fin 3 → κ)) :=
      he ▸ Submodule.mem_top
    simp at hm
  haveI : IsSimpleModule (MonoidAlgebra κ G) (Fin 3 → κ) := by
    refine { eq_bot_or_eq_top := fun N => ?_ }
    have hN := h (N.restrictScalars κ) (fun g _ v hv => by
      have hv' : (MonoidAlgebra.single g (1 : κ)) • v ∈ N := N.smul_mem _ hv
      simpa [hsm, GDet.repAlg, MonoidAlgebra.lift_single] using hv')
    rcases hN with hN | hN
    · left
      apply Submodule.restrictScalars_injective κ
      simpa using hN
    · right
      apply Submodule.restrictScalars_injective κ
      simpa using hN
  have hschur :=
    IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := MonoidAlgebra κ G) (V := Fin 3 → κ) κ
  intro M
  let f : Module.End (Module.End (MonoidAlgebra κ G) (Fin 3 → κ)) (Fin 3 → κ) :=
    { toFun := fun v => M *ᵥ v
      map_add' := fun v w => Matrix.mulVec_add _ _ _
      map_smul' := fun e v => by
        obtain ⟨c, rfl⟩ := hschur.2 e
        simp [Module.End.smul_def, Module.algebraMap_end_apply, Matrix.mulVec_smul] }
  obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → κ))
  refine ⟨r, ?_⟩
  ext a b
  have hb := congrFun (hr (Pi.single b 1) (by simp)) a
  simpa [f, hsm] using hb.symm
end Field
section Unip
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
end Unip
end UpperTheory.V.Pr.Thick
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {κ K G : Type} [Field κ] [Field K] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution [IsAlgClosed κ] (j : κ →+* K) (σ : G →* Matrix (Fin 3) (Fin 3) K)
    (hσ : ∀ g, σ g 1 0 = 0 ∧ σ g 1 2 = 0) (ρ : G →* Matrix (Fin 3) (Fin 3) κ)
    (h : (GDet.ofRep ρ).map j = GDet.ofRep σ) : ¬ MatIrr ⊤ ρ := by
  intro hirr
  have hsurj := repAlg_surjective_of_matIrr_fin_three ρ hirr
  have hrow := th_row j σ hσ
  let ψ := mid (th j σ) hrow
  have L : ∀ y, GDet.repAlg ρ κ y = 0 → ψ y = 0 := by
    intro y hy
    have h1 := charpoly_th h y
    rw [chi_ofRep, hy, Matrix.charpoly_zero] at h1
    have h2 := root_row (th j σ y) (hrow y).1 (hrow y).2
    rw [h1] at h2
    show th j σ y 1 1 = 0
    simpa using h2
  choose e he using fun a b : Fin 3 => hsurj (Matrix.single a b (1 : κ))
  have hsq : ∀ a b, a ≠ b → ψ (e a b) = 0 := by
    intro a b hab
    have h3 := L (e a b * e a b) (by
      rw [map_mul, he]
      exact Matrix.single_mul_single_of_ne (1 : κ) a b a hab.symm 1)
    rw [map_mul] at h3
    exact mul_self_eq_zero.mp h3
  have hd : ∀ a b, ψ (e a a) = ψ (e a b) * ψ (e b a) := by
    intro a b
    have h3 := L (e a a - e a b * e b a) (by rw [map_sub, map_mul, he, he, he]; simp)
    rw [map_sub, map_mul, sub_eq_zero] at h3
    exact h3
  have h1 := L (1 - (e 0 0 + e 1 1 + e 2 2)) (by
    rw [map_sub, map_add, map_add, he, he, he, map_one]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.single_apply, Matrix.one_apply])
  rw [map_sub, map_one, map_add, map_add, hd 0 1, hd 1 2, hd 2 0, hsq 0 1 (by decide),
    hsq 1 2 (by decide), hsq 2 0 (by decide)] at h1
  simp at h1
end UpperTheory.V.Pr.Thick
