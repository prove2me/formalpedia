-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.split_of_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:05:36.205695+00:00
-- url     : https://prove2.me/submissions/0e2f74f2-fcc0-4b01-a5f7-c3fb3c7be0bc

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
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



set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {κ K G : Type} [Field κ] [Field K] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution [IsAlgClosed κ] (j : κ →+* K) (σ : G →* Matrix (Fin 3) (Fin 3) K)
    (hσ : ∀ g, σ g 1 0 = 0 ∧ σ g 1 2 = 0) (D : GDet 3 κ G) (h : D.map j = GDet.ofRep σ)
    (I : TwoSidedIdeal (MonoidAlgebra κ G)) (hI : ∀ y ∈ I, th j σ y = 0)
    (hss : IsSemisimpleRing I.ringCon.Quotient) :
    ∃ y : Fin 3 → K, y 1 = 1 ∧ ∀ g, σ g *ᵥ y = σ g 1 1 • y := by
  have hrow : ∀ g, ∃ a, j a = σ g 1 1 := by
    intro g
    have hc := charpoly_th h (MonoidAlgebra.single g 1)
    rw [th_single, map_one, one_smul] at hc
    have hr := root_row (σ g) (hσ g).1 (hσ g).2
    rw [hc] at hr
    have hne : (D.chi (MonoidAlgebra.single g 1)).map j ≠ 0 := by
      rw [← hc]
      exact (Matrix.charpoly_monic _).ne_zero
    have hmem : σ g 1 1 ∈ ((D.chi (MonoidAlgebra.single g 1)).map j).roots :=
      (Polynomial.mem_roots hne).mpr hr
    rw [(IsAlgClosed.splits _).roots_map_of_ne_zero hne, Multiset.mem_map] at hmem
    obtain ⟨a, -, ha⟩ := hmem
    exact ⟨a, ha⟩
  have hker : I.ringCon ≤ RingCon.ker (th j σ) := by
    intro x y hxy
    rw [TwoSidedIdeal.rel_iff] at hxy
    have := hI _ hxy
    rw [map_sub, sub_eq_zero] at this
    exact this
  let τ : I.ringCon.Quotient →+* Matrix (Fin 3) (Fin 3) K := I.ringCon.lift (th j σ) hker
  let ψ : I.ringCon.Quotient →+* Module.End K (Fin 3 → K) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) K ≃ₐ[K] _).toRingEquiv.toRingHom.comp τ
  letI : Module I.ringCon.Quotient (Fin 3 → K) := Module.compHom (Fin 3 → K) ψ
  have hsmul : ∀ (y : MonoidAlgebra κ G) (v : Fin 3 → K),
      (I.ringCon.mk' y) • v = th j σ y *ᵥ v := by
    intro y v
    show ψ (I.ringCon.mk' y) v = _
    simp [ψ, τ, RingCon.lift_mk']
  let W : Submodule I.ringCon.Quotient (Fin 3 → K) :=
    { carrier := {v | v 1 = 0}
      add_mem' := by
        intro a b ha hb
        simp_all
      zero_mem' := by simp
      smul_mem' := by
        intro r v hv
        obtain ⟨y, rfl⟩ := RingCon.mk'_surjective _ r
        simp only [Set.mem_setOf_eq] at hv ⊢
        rw [hsmul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, (th_row j σ hσ y).1,
          (th_row j σ hσ y).2, hv]
        simp }
  obtain ⟨C, hWC⟩ := exists_isCompl W
  have he : (Pi.single 1 1 : Fin 3 → K) ∈ W ⊔ C := by
    rw [hWC.sup_eq_top]
    trivial
  obtain ⟨w, hw, c, hcC, hwc⟩ := Submodule.mem_sup.mp he
  have hw1 : w 1 = 0 := hw
  have hc1 : c 1 = 1 := by
    have := congr_fun hwc 1
    simp only [Pi.add_apply, hw1, zero_add, Pi.single_eq_same] at this
    exact this
  refine ⟨c, hc1, fun g => ?_⟩
  obtain ⟨a, ha⟩ := hrow g
  have h1 : (I.ringCon.mk' (MonoidAlgebra.single g 1)) • c -
      (I.ringCon.mk' (MonoidAlgebra.single 1 a)) • c ∈ W ⊓ C := by
    refine ⟨?_, C.sub_mem (C.smul_mem _ hcC) (C.smul_mem _ hcC)⟩
    show (_ : Fin 3 → K) 1 = 0
    rw [hsmul, hsmul, th_single, th_single]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hσ g).1, (hσ g).2, hc1, ha]
  rw [hWC.inf_eq_bot, Submodule.mem_bot, hsmul, hsmul, th_single, th_single, sub_eq_zero] at h1
  simp [ha] at h1
  rw [h1]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
end UpperTheory.V.Pr.Thick
