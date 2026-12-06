-- Prove2me | solution 1 for GlobalTheory.T.quadratic_basis_integral_order
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:16.660398+00:00
-- url     : https://prove2.me/submissions/86b48372-b524-4894-bdf7-32df3175d342

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_e5.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrderStatement
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_GoodRing_exists_subring
import Theorems.hex_23.hex_59.Thm_GlobalTheory_CompanionTheory_SW_GoodRing_sigR_algebraMap
import Theorems.hex_fc.hex_3c.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_abs_main
import Theorems.hex_af.hex_16.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_sigR_incl
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_normalizedAbv_apply
import Theorems.hex_16.hex_d0.Thm_GroundTheory_Global_normalizedAbv_of_irreducible
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem split_content : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (b₂ : Module.Basis (Fin 2) F E) (D : F), b₂ 0 = 1 → σ (b₂ 1) = -b₂ 1 → b₂ 1 * b₂ 1 = algebraMap F E D → ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (algebraMap F (Fv F v) D) = 1 → Valued.v (algebraMap F (Fv F v) 2) = 1 → (∀ k j, (Algebra.TensorProduct.basis (Fv F v) b₂).repr (inclR (Fv F v) (b k)) j ∈ v.adicCompletionIntegers F) → (∀ j k, (Algebra.TensorProduct.basis (Fv F v) b).repr (inclR (Fv F v) (b₂ j)) k ∈ v.adicCompletionIntegers F) → ∀ e : Fv F v, e ^ 2 = algebraMap F (Fv F v) D → ¬ IsField (Fv F v ⊗[F] E) ∧ ∃ c : ℕ × ℕ → Fv F v ⊗[F] E, (∀ i, IsUnit (c i) ∧ c i ∈ intK b v) ∧ (∀ i, ∃ t : Fv F v, algebraMap (Fv F v) (Fv F v ⊗[F] E) t = sigR (Fv F v) σ (c i) * c i ∧ ‖t‖ = ((qv v : ℝ) ^ (i.1 + i.2))⁻¹) ∧ (∀ x ∈ intK b v, IsUnit x → ∃ i, ∃ u ∈ intK b v, ∃ u' ∈ intK b v, u * u' = 1 ∧ x = c i * u) ∧ (∀ i j, ∀ u ∈ intK b v, ∀ u' ∈ intK b v, u * u' = 1 → c i = c j * u → i = j) := by
  intro F E _ _ _ _ _ σ _ d b b₂ D hb0 hσ1 hD v hD1 h21 hBC hCB
  set K := Fv F v with hK
  set B := Algebra.TensorProduct.basis K b₂ with hB
  set C := Algebra.TensorProduct.basis K b with hC
  intro e he
  let Rs : Subring K := (v.adicCompletionIntegers F).toSubring
  have hB0 : B 0 = 1 := by
    rw [hB, Algebra.TensorProduct.basis_apply, hb0]; rfl
  have hB1 : B 1 = inclR K (b₂ 1) := by
    rw [hB, Algebra.TensorProduct.basis_apply]; rfl
  have hBD : B 1 * B 1 = algebraMap K (K ⊗[F] E) (algebraMap F K D) := by
    rw [hB1, ← map_mul, hD]
    show (1 : Fv F v) ⊗ₜ[F] algebraMap F E D = (algebraMap F (Fv F v) D) ⊗ₜ[F] (1 : E)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have hDR : algebraMap F K D ∈ Rs := hD1.le
  obtain ⟨O', hOC, hOB'⟩ := GlobalTheory.CompanionTheory.SW.GoodRing.exists_subring Rs B C (algebraMap F K D) hB0 hBD hDR
    (fun k j => by
      have := hBC k j
      rwa [show inclR K (b k) = C k by rw [hC, Algebra.TensorProduct.basis_apply]; rfl] at this)
    (fun j k => by
      have := hCB j k
      rwa [show inclR K (b₂ j) = B j by rw [hB, Algebra.TensorProduct.basis_apply]; rfl] at this)
  have hS : ∀ y, y ∈ intK b v ↔ ∀ j, B.repr y j ∈ Rs := fun y =>
    Iff.trans (Iff.rfl) ((hOC y).symm.trans (hOB' y))
  have hve : Valued.v e = 1 := by
    have h1 : Valued.v e ^ 2 = 1 := by rw [← map_pow, he, hD1]
    exact (pow_eq_one_iff.1 h1).resolve_right two_ne_zero
  have he0 : e ≠ 0 := fun h => by
    rw [h, map_zero] at hve
    exact zero_ne_one hve
  have hv2 : Valued.v (2 : K) = 1 := by simpa [map_ofNat] using h21
  have h20 : (2 : K) ≠ 0 := fun h => by
    rw [h, map_zero] at hv2
    exact zero_ne_one hv2
  have heR : e ∈ Rs := hve.le
  have heR' : e⁻¹ ∈ Rs := by
    show Valued.v e⁻¹ ≤ 1
    rw [map_inv₀, hve, inv_one]
  have h2R : (2 : K)⁻¹ ∈ Rs := by
    show Valued.v (2 : K)⁻¹ ≤ 1
    rw [map_inv₀, hv2, inv_one]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hϖ' : (ϖ : K)⁻¹ ∉ Rs := fun h =>
    hϖ.not_isUnit (IsUnit.of_mul_eq_one (⟨(ϖ : K)⁻¹, h⟩ : v.adicCompletionIntegers F)
      (Subtype.ext (mul_inv_cancel₀ hϖ0)))
  have hfac : ∀ a ∈ Rs, a ≠ 0 → ∃ (u : K) (n : ℕ), u ∈ Rs ∧ u⁻¹ ∈ Rs ∧ a = u * (ϖ : K) ^ n := by
    intro a ha ha0
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨a, ha⟩ : v.adicCompletionIntegers F)) (fun h => ha0 (congrArg Subtype.val h)) hϖ
    refine ⟨((u : v.adicCompletionIntegers F) : K), n, (u : v.adicCompletionIntegers F).2, ?_, ?_⟩
    · have e1 : ((u : v.adicCompletionIntegers F) : K)⁻¹ =
          (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) : K) := by
        exact inv_eq_of_mul_eq_one_right (congrArg Subtype.val u.mul_inv)
      rw [e1]
      exact (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F)).2
    · exact congrArg Subtype.val hu
  obtain ⟨hnf, c, c1, c2, c3, c4⟩ := abs_main Rs (sigR K σ) B hB0 e h20 he0 (by rw [he]; exact hBD)
    (fun t => GlobalTheory.CompanionTheory.SW.GoodRing.sigR_algebraMap σ v t) (by rw [hB1, sigR_incl, hσ1, map_neg]) heR heR' h2R
    (ϖ : K) hϖ0 ϖ.2 hϖ' hfac (intK b v) hS
  refine ⟨hnf, c, c1, fun i => ⟨(ϖ : K) ^ (i.1 + i.2), c2 i, ?_⟩, c3, c4⟩
  have hn := GroundTheory.Global.normalizedAbv_of_irreducible v hϖ
  rw [GroundTheory.Global.normalizedAbv_apply] at hn
  rw [norm_pow, hn, inv_pow]
  simp [qv]
end GlobalTheory.CompanionTheory.SW.SplitIdeals
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (b₂ : Module.Basis (Fin 2) F E) (D : F), b₂ 0 = 1 → σ (b₂ 1) = -b₂ 1 → b₂ 1 * b₂ 1 = algebraMap F E D → ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (algebraMap F (Fv F v) D) = 1 → Valued.v (algebraMap F (Fv F v) 2) = 1 → (∀ k j, (Algebra.TensorProduct.basis (Fv F v) b₂).repr (inclR (Fv F v) (b k)) j ∈ v.adicCompletionIntegers F) → (∀ j k, (Algebra.TensorProduct.basis (Fv F v) b).repr (inclR (Fv F v) (b₂ j)) k ∈ v.adicCompletionIntegers F) → ∀ e : Fv F v, e ^ 2 = algebraMap F (Fv F v) D → ¬ IsField (Fv F v ⊗[F] E) ∧ ∃ c : ℕ × ℕ → Fv F v ⊗[F] E, (∀ i, IsUnit (c i) ∧ c i ∈ intK b v) ∧ (∀ i, ∃ t : Fv F v, algebraMap (Fv F v) (Fv F v ⊗[F] E) t = sigR (Fv F v) σ (c i) * c i ∧ ‖t‖ = ((qv v : ℝ) ^ (i.1 + i.2))⁻¹) ∧ (∀ x ∈ intK b v, IsUnit x → ∃ i, ∃ u ∈ intK b v, ∃ u' ∈ intK b v, u * u' = 1 ∧ x = c i * u) ∧ (∀ i j, ∀ u ∈ intK b v, ∀ u' ∈ intK b v, u * u' = 1 → c i = c j * u → i = j) := by
  first | exact @GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content | exact GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content | (intros; apply GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content <;> assumption)
