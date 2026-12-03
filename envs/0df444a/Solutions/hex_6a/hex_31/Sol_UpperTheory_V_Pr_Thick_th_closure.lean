-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.th_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:02:51.907676+00:00
-- url     : https://prove2.me/submissions/141f05f4-3093-4974-b643-1cf3c5e18280

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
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
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] [IsLocalRing Q] [IsNoetherianRing Q] (I : Ideal A)
    (f : A →+* Q) (hf : ∀ a ∈ I, f a ∈ maximalIdeal Q) (σ : G →* Matrix (Fin n) (Fin n) Q)
    (hσ : ∀ i j, AdicCont (maximalIdeal Q) fun g => σ g i j) (S : Set (MonoidAlgebra A G))
    (hS : ∀ z ∈ S, th f σ z = 0) {y : MonoidAlgebra A G} (hy : y ∈ closureIdeal I S) : th f σ y = 0 := by
  ext i k
  have hm : maximalIdeal Q ≠ ⊤ := (maximalIdeal.isMaximal Q).ne_top
  have key : ∀ N : ℕ, th f σ y i k ∈ maximalIdeal Q ^ N := by
    intro N
    let π : Matrix (Fin n) (Fin n) Q →+* Matrix (Fin n) (Fin n) (Q ⧸ maximalIdeal Q ^ N) :=
      (Ideal.Quotient.mk (maximalIdeal Q ^ N)).mapMatrix
    let ψ : G →* Matrix (Fin n) (Fin n) (Q ⧸ maximalIdeal Q ^ N) := π.toMonoidHom.comp σ
    have hker : (ψ.ker : Set G) = ⋂ a, ⋂ b, {g | Ideal.Quotient.mk (maximalIdeal Q ^ N) (σ g a b) =
        (1 : Matrix (Fin n) (Fin n) (Q ⧸ maximalIdeal Q ^ N)) a b} := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · intro h a b
        rw [← h]
        rfl
      · intro h
        ext a b
        exact h a b
    have hopen : IsOpen (ψ.ker : Set G) := by
      rw [hker]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => (hσ a b N).isOpen_fiber _
    let H : OpenNormalSubgroup G :=
      { toOpenSubgroup := { toSubgroup := ψ.ker, isOpen' := hopen }, isNormal' := MonoidHom.normal_ker ψ }
    have hy' := (TwoSidedIdeal.mem_iInf _).mp ((TwoSidedIdeal.mem_iInf _).mp hy N) H
    have hle : TwoSidedIdeal.span (S ∪ {z : MonoidAlgebra A G | ∃ a ∈ I ^ N, z = MonoidAlgebra.single 1 a} ∪
        {z : MonoidAlgebra A G | ∃ h ∈ H, z = MonoidAlgebra.single h 1 - 1}) ≤ TwoSidedIdeal.ker (π.comp (th f σ)) := by
      rw [TwoSidedIdeal.span_le]
      rintro z ((hz | ⟨a, ha, rfl⟩) | ⟨h, hh, rfl⟩)
      · simp [TwoSidedIdeal.mem_ker, hS z hz]
      · have hfa : f a ∈ maximalIdeal Q ^ N := by
          have h1 : Ideal.map f (I ^ N) ≤ maximalIdeal Q ^ N := by
            rw [Ideal.map_pow]
            exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) N
          exact h1 (Ideal.mem_map_of_mem f ha)
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
        ext a' b'
        simp [π, th_single, Ideal.Quotient.eq_zero_iff_mem.mpr hfa]
      · have hh' : ψ h = 1 := hh
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply, map_sub, th_single, map_one, map_one,
          one_smul, map_sub, map_one]
        rw [← hh']
        simp [ψ]
    have h0 := (TwoSidedIdeal.mem_ker _).mp (hle hy')
    have h1 := congrFun (congrFun h0 i) k
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have := (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal Q) hm) ▸ (Submodule.mem_iInf _).mpr key
  simpa using this
end UpperTheory.V.Pr.Thick
