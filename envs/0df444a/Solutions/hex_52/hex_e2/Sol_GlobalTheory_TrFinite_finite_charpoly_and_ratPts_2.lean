-- Prove2me | solution 2 for GlobalTheory.TrFinite.finite_charpoly_and_ratPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:07.774578+00:00
-- url     : https://prove2.me/submissions/01466b5e-97a5-4558-890a-fc6156dd513f

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_TrFinite_finite_preimage_of_nhds_zero
import Theorems.hex_dd.hex_70.Thm_GlobalTheory_TrFinite_continuous_coeff_charpoly
import Theorems.hex_30.hex_8d.Thm_GlobalTheory_TrFinite_charpoly_conj_ratEmb
import Theorems.hex_4b.hex_bf.Thm_GlobalTheory_TrFinite_finite_ratEmb_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_5c.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_isTopRing
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_d6.Thm_GlobalTheory_RationalDiscrete_exists_nhds_zero_inclR
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.TrFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.TrFinite
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (C : Set (GAd σ J)), IsCompact C →
    {Q : E[X] | ∃ γ : GRat σ J, γ.1.1.charpoly = Q ∧ ∃ x, x⁻¹ * ratEmb σ J γ * x ∈ C}.Finite ∧
      ∀ x, {γ : GRat σ J | x⁻¹ * ratEmb σ J γ * x ∈ C}.Finite := by
  intro F E _ _ _ _ _ σ _ n J C hC
  haveI := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.isTopRing (F := F) (E := E)
  refine ⟨?_, fun x => ?_⟩
  ·
    let c : Fin (n + 1) → GAd σ J → AF F ⊗[F] E := fun i g =>
      (((matHom (AF F) σ J g : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E))).charpoly.coeff i
    have hc : ∀ i, Continuous (c i) := fun i =>
      (continuous_coeff_charpoly n i).comp (Units.continuous_val.comp continuous_subtype_val)
    obtain ⟨U, hU, hU0⟩ := GlobalTheory.RationalDiscrete.exists_nhds_zero_inclR (F := F) (E := E)
    let T : Fin (n + 1) → Set E := fun i => {e | (inclR (AF F)).toAddMonoidHom e ∈ c i '' C}
    have hT : ∀ i, (T i).Finite := fun i =>
      finite_preimage_of_nhds_zero _ hU hU0 (hC.image (hc i))
    let S := {Q : E[X] | ∃ γ : GRat σ J, γ.1.1.charpoly = Q ∧ ∃ x, x⁻¹ * ratEmb σ J γ * x ∈ C}
    let φ : E[X] → Fin (n + 1) → E := fun Q i => Q.coeff i
    have hdeg : ∀ Q ∈ S, Q.natDegree = n := by
      rintro Q ⟨γ, rfl, -⟩
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hinj : Set.InjOn φ S := fun P hP Q hQ h => by
      ext i
      by_cases hi : i ≤ n
      · exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
      · push_neg at hi
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg P hP]; exact hi),
          coeff_eq_zero_of_natDegree_lt (by rw [hdeg Q hQ]; exact hi)]
    have himg : φ '' S ⊆ Set.pi Set.univ T := by
      rintro _ ⟨Q, ⟨γ, rfl, x, hx⟩, rfl⟩ i -
      refine ⟨_, hx, ?_⟩
      change (((matHom (AF F) σ J (x⁻¹ * ratEmb σ J γ * x) : GL (Fin n) (AF F ⊗[F] E)) :
        Matrix (Fin n) (Fin n) (AF F ⊗[F] E))).charpoly.coeff i = inclR (AF F) (γ.1.1.charpoly.coeff i)
      rw [charpoly_conj_ratEmb, coeff_map]
    exact Set.Finite.of_finite_image ((Set.Finite.pi hT).subset himg) hinj
  · have hK : IsCompact ((fun g => x * g * x⁻¹) '' C) :=
      hC.image ((continuous_const.mul continuous_id).mul continuous_const)
    refine (finite_ratEmb_mem σ J hK).subset fun γ hγ => ⟨_, hγ, ?_⟩
    change x * (x⁻¹ * ratEmb σ J γ * x) * x⁻¹ = ratEmb σ J γ
    group
end GlobalTheory.TrFinite
