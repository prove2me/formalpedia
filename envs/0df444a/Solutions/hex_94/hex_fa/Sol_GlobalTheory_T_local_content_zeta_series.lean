-- Prove2me | solution 1 for GlobalTheory.T.local_content_zeta_series
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:23:21.443198+00:00
-- url     : https://prove2.me/submissions/d71c0192-9d5a-43d0-acd9-e16fe7344302

import Mathlib
import Definitions.hex_92.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeries
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_3e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeriesStatement
import Theorems.hex_2d.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_GoodRing_exists_subring
import Theorems.hex_23.hex_59.Thm_GlobalTheory_CompanionTheory_SW_GoodRing_sigR_algebraMap
import Theorems.hex_fc.hex_3c.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_abs_main
import Theorems.hex_af.hex_16.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_sigR_incl
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_Content_hasSum_field
import Theorems.hex_18.hex_5b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_Content_hasSum_split
import Theorems.hex_42.hex_63.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_Content_one_lt_qv
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_QNorm_isSquare_of_isSquare_residue_odd
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis
import Theorems.hex_2c.hex_61.Thm_GlobalTheory_T_integral_almost_all_places
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_T_local_unit_scaling_norm_measure
import Theorems.hex_2a.hex_05.Thm_GlobalTheory_T_quadratic_basis_integral_unramified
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
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.quadratic_basis_integral_order : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (b₂ : Module.Basis (Fin 2) F E) (D : F), b₂ 0 = 1 → σ (b₂ 1) = -b₂ 1 → b₂ 1 * b₂ 1 = algebraMap F E D → ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (algebraMap F (Fv F v) D) = 1 → Valued.v (algebraMap F (Fv F v) 2) = 1 → (∀ k j, (Algebra.TensorProduct.basis (Fv F v) b₂).repr (inclR (Fv F v) (b k)) j ∈ v.adicCompletionIntegers F) → (∀ j k, (Algebra.TensorProduct.basis (Fv F v) b).repr (inclR (Fv F v) (b₂ j)) k ∈ v.adicCompletionIntegers F) → ∀ e : Fv F v, e ^ 2 = algebraMap F (Fv F v) D → ¬ IsField (Fv F v ⊗[F] E) ∧ ∃ c : ℕ × ℕ → Fv F v ⊗[F] E, (∀ i, IsUnit (c i) ∧ c i ∈ intK b v) ∧ (∀ i, ∃ t : Fv F v, algebraMap (Fv F v) (Fv F v ⊗[F] E) t = sigR (Fv F v) σ (c i) * c i ∧ ‖t‖ = ((qv v : ℝ) ^ (i.1 + i.2))⁻¹) ∧ (∀ x ∈ intK b v, IsUnit x → ∃ i, ∃ u ∈ intK b v, ∃ u' ∈ intK b v, u * u' = 1 ∧ x = c i * u) ∧ (∀ i j, ∀ u ∈ intK b v, ∀ u' ∈ intK b v, u * u' = 1 → c i = c j * u → i = j) := by
  first | exact @GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content | exact GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content | (intros; apply GlobalTheory.CompanionTheory.SW.SplitIdeals.split_content <;> assumption)
end
section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content
theorem content : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∃ (ι : Type) (_ : Countable ι) (c : ι → Fv F v ⊗[F] E) (w : ι → ℕ), IsContent σ b v c w ∧ ∀ s : ℕ, 1 ≤ s → HasSum (fun i => (((qv v : ℝ) ^ w i)⁻¹) ^ s) (zetaV E v s) := by
  intro F E _ _ _ _ _ σ h d b
  have hinv : ∀ x, σ (σ x) = x := fun x => by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [h.2.2.2, h.2.2.2, star_star]
  have hne : ∃ x, σ x ≠ x := by
    by_contra hc
    push_neg at hc
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace E))
    have hreal : w.IsReal := by
      rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.isReal_mk_iff,
        NumberField.ComplexEmbedding.isReal_iff]
      refine RingHom.ext fun x ↦ ?_
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
      change star (w.embedding x) = w.embedding x
      rw [← h.2.2.2, hc]
    exact NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (h.2.1.isComplex w) hreal
  obtain ⟨D, b₂, hsq, hb0, hσ1, hD⟩ := GlobalTheory.QuadNormBase.exists_basis F E σ h.2.2.1 hinv hne
  have hD0 : D ≠ 0 := fun h0 => hsq (h0 ▸ IsSquare.zero)
  have I := GlobalTheory.T.integral_almost_all_places F E σ h
  filter_upwards [(I d b).2 D hD0, (I d b).2 2 two_ne_zero,
    Filter.eventually_all.2 fun k => (I 2 b₂).1 (b k),
    Filter.eventually_all.2 fun j => (I d b).1 (b₂ j)] with v hD1 h21 hBC hCB
  have hq := one_lt_qv v
  by_cases hres : ∃ e : v.adicCompletionIntegers F, Valued.v ((e : Fv F v) ^ 2 - algebraMap F (Fv F v) D) < 1
  · obtain ⟨e, he⟩ : ∃ e : Fv F v, e ^ 2 = algebraMap F (Fv F v) D := by
      obtain ⟨e, he⟩ := hres
      have hDR : algebraMap F (Fv F v) D ∈ v.adicCompletionIntegers F := hD1.le
      have h2' : Valued.v (2 : Fv F v) = 1 := by simpa [map_ofNat] using h21
      have := GlobalTheory.QNorm.isSquare_of_isSquare_residue_odd F v h2' ⟨_, hDR⟩ hD1 ?_
      · obtain ⟨r, hr⟩ := this
        exact ⟨r, by rw [pow_two]; exact hr.symm⟩
      · refine ⟨IsLocalRing.residue _ e, ?_⟩
        rw [← map_mul, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
        intro h1
        have : Valued.v ((e : Fv F v) ^ 2 - algebraMap F (Fv F v) D) = 1 := by
          rw [← Valuation.map_neg]
          simpa [pow_two] using h1
        exact absurd he (by rw [this]; exact lt_irrefl _)
    obtain ⟨hnf, c, c1, c3, c4, c5⟩ := GlobalTheory.T.quadratic_basis_integral_order F E σ h d b b₂ D hb0 hσ1 hD v hD1 h21 hBC hCB e he
    refine ⟨ℕ × ℕ, inferInstance, c, fun i => i.1 + i.2, ⟨c1, ?_, c3, c4, c5⟩, ?_⟩
    · intro i lam hlam
      obtain ⟨t, ht, hn⟩ := c3 i
      exact GlobalTheory.T.local_unit_scaling_norm_measure F E σ h d b v lam hlam (c i) t _ (c1 i).1 ht hn
    · intro s hs
      rw [zetaV, if_neg hnf]
      exact hasSum_split _ hq s hs
  · obtain ⟨hf, c, c1, c3, c4, c5⟩ := GlobalTheory.T.quadratic_basis_integral_unramified F E σ h d b b₂ D hb0 hσ1 hD v hD1 h21 hBC hCB hres
    refine ⟨ℕ, inferInstance, c, fun i => 2 * i, ⟨c1, ?_, c3, c4, c5⟩, ?_⟩
    · intro i lam hlam
      obtain ⟨t, ht, hn⟩ := c3 i
      exact GlobalTheory.T.local_unit_scaling_norm_measure F E σ h d b v lam hlam (c i) t _ (c1 i).1 ht hn
    · intro s hs
      rw [zetaV, if_pos hf]
      exact hasSum_field _ hq s hs
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content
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
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∃ (ι : Type) (_ : Countable ι) (c : ι → Fv F v ⊗[F] E) (w : ι → ℕ), IsContent σ b v c w ∧ ∀ s : ℕ, 1 ≤ s → HasSum (fun i => (((qv v : ℝ) ^ w i)⁻¹) ^ s) (zetaV E v s) := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content | exact GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content <;> assumption)
