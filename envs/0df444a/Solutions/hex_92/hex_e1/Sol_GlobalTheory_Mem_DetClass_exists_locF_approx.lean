-- Prove2me | solution 1 for GlobalTheory.Mem.DetClass.exists_locF_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:32:31.541126+00:00
-- url     : https://prove2.me/submissions/0f4591b9-faeb-4339-a6e2-5adc596465e2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_00.hex_aa.Thm_GlobalTheory_Mem_DetClass_exists_nat_valued_lt_finset
import Theorems.hex_ab.hex_00.Thm_GlobalTheory_Mem_DetClass_compAt_ne_zero
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_Mem_DetClass_compAt_prod_locF
import Theorems.hex_fa.hex_7a.Thm_GlobalTheory_Mem_DetClass_div_sub_one_lt
import Theorems.hex_52.hex_39.Thm_GlobalTheory_Mem_DetClass_finite_compAt_ne_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace GlobalTheory.Mem.DetClass
theorem _root_.solution (a : Ideles L) (T₀ : Set (HeightOneSpectrum (𝓞 L))) (hT₀ : T₀.Finite)
    (ha : ∀ N : ℕ, 0 < N → ∃ k : F, ∀ P, Valued.v (compAt P a - algebraMap L _ (algebraMap F L k)) ≤
      Valued.v (N : P.adicCompletion L)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (k : Fˣ) (b : Ideles L), a = b * ∏ v ∈ S, locF F v k ∧
      b ∈ unitIdl L ∧ ∀ P ∈ T₀, Valued.v (compAt P b - 1) < 1 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ P, P ∈ T₀ ∨ Valued.v (compAt P a) ≠ 1 → P.under (𝓞 F) ∈ S :=
    ⟨(hT₀.union (finite_compAt_ne_one a)).toFinset.image fun P => P.under (𝓞 F), fun P hP =>
      Finset.mem_image.2 ⟨P, (Set.Finite.mem_toFinset _).2 hP, rfl⟩⟩
  obtain ⟨N, hN, hlt⟩ := exists_nat_valued_lt_finset (S.biUnion (aboveF (L := L) F))
    (fun P => Valued.v (compAt P a)) fun P => (Valuation.ne_zero_iff _).2 (compAt_ne_zero P a)
  obtain ⟨k, hk⟩ := ha N hN
  have h1 : ∀ P, P.under (𝓞 F) ∈ S →
      Valued.v (compAt P a - algebraMap L _ (algebraMap F L k)) < Valued.v (compAt P a) := fun P hP =>
    (hk P).trans_lt (hlt P (Finset.mem_biUnion.2 ⟨_, hP, (Set.Finite.mem_toFinset _).2 rfl⟩))
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, k ≠ 0 → (u : F) = k := by
    by_cases h : k = 0
    · exact ⟨1, fun h' => absurd h h'⟩
    · exact ⟨Units.mk0 k h, fun _ => rfl⟩
  have h2 : ∀ P, P.under (𝓞 F) ∈ S → Valued.v (compAt P (a / ∏ v ∈ S, locF F v u) - 1) < 1 := by
    intro P hP
    obtain ⟨h, h'⟩ := div_sub_one_lt _ (h1 P hP)
    have hk0 : k ≠ 0 := fun h0 => h (by rw [h0, map_zero, map_zero])
    rw [map_div, compAt_prod_locF, if_pos hP, hu hk0]
    exact h'
  have h3 : ∀ P, Valued.v (compAt P (a / ∏ v ∈ S, locF F v u)) = 1 := by
    intro P
    by_cases hP : P.under (𝓞 F) ∈ S
    · have := Valuation.map_one_add_of_lt _ (h2 P hP)
      rwa [add_sub_cancel] at this
    · rw [map_div, compAt_prod_locF, if_neg hP, div_one]
      by_contra h
      exact hP (hS P (Or.inr h))
  exact ⟨S, u, a / ∏ v ∈ S, locF F v u, (div_mul_cancel _ _).symm, h3,
    fun P hP => h2 P (hS P (Or.inl hP))⟩
end GlobalTheory.Mem.DetClass
