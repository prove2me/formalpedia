-- Prove2me | solution 1 for GlobalTheory.SkewPlaneIdeal.skewPlaneIdeal_ne_zero_and_count_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:11:43.603369+00:00
-- url     : https://prove2.me/submissions/2ec7aea9-703e-4edf-a50f-f96c619865b9

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_27.hex_a6.Thm_GlobalTheory_AdelicU_primesOver_eq_split
import Theorems.hex_b9.hex_2f.Thm_GlobalTheory_AdelicU_valued_apply_eq_valuation
import Theorems.hex_ac.hex_6e.Thm_GlobalTheory_SkewPlaneIdeal_col_prim
import Theorems.hex_a6.hex_5a.Thm_GlobalTheory_SkewPlaneIdeal_count_eq_zero_of_valuation
import Theorems.hex_a2.hex_b9.Thm_GlobalTheory_SkewPlaneIdeal_exists_denom
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_SkewPlaneIdeal_exists_unit_mul_integral
import Theorems.hex_82.hex_43.Thm_GlobalTheory_SkewPlaneIdeal_exists_valued_le
import Theorems.hex_71.hex_a3.Thm_GlobalTheory_SkewPlaneIdeal_form_add_left
import Theorems.hex_4a.hex_82.Thm_GlobalTheory_SkewPlaneIdeal_form_add_right
import Theorems.hex_57.hex_3f.Thm_GlobalTheory_SkewPlaneIdeal_form_smul_left
import Theorems.hex_9d.hex_f4.Thm_GlobalTheory_SkewPlaneIdeal_form_smul_right
import Theorems.hex_74.hex_83.Thm_GlobalTheory_SkewPlaneIdeal_form_swap
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_SkewPlaneIdeal_map_dotProduct
import Theorems.hex_93.hex_23.Thm_GlobalTheory_SkewPlaneIdeal_mem_splitLat_of_mem
import Theorems.hex_9b.hex_46.Thm_GlobalTheory_T_valuation_le_one_of_integral_trace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
namespace GlobalTheory.SkewPlaneIdeal
theorem codiff_le_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ B.P →
    ∀ c : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * c))) → w.valuation E c ≤ 1 :=
  GlobalTheory.T.valuation_le_one_of_integral_trace
end GlobalTheory.SkewPlaneIdeal
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n n₁ : ℕ} (H : Plane E n n₁) (Y : Spc F E n) (Y₁ : Spc F E n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → Y.IsSkew σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → i₀ < n → i₁ < n →
    H.𝔟 ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ B.P → FractionalIdeal.count E w H.𝔟 = 0 := by
  intro F E _ _ _ _ _ σ B n n₁ H Y Y₁ i₀ i₁ r s hB hY hH hi₀ hi₁
  have hσ : ∀ z, σ (σ z) = z := cm_conj_conj hB.cm
  have hyx : form σ Y.J H.y H.x = -1 := by rw [form_swap σ hσ Y.J hY.skew, hH.xy, map_one]
  have hxι : ∀ u, form σ Y.J H.x (H.ι *ᵥ u) = 0 := fun u => by
    rw [form_swap σ hσ Y.J hY.skew, (hH.orth u).1, map_zero, neg_zero]

  have hco : ∀ z ∈ Y.L, form σ Y.J z H.y • H.x ∈ Y.L ∧ (-form σ Y.J z H.x) • H.y ∈ Y.L ∧
      ∀ a : E, form σ Y.J (a • H.x) z = a * σ (-form σ Y.J z H.x) := by
    intro z hz
    obtain ⟨a, t, u, ha, ht, _, rfl⟩ := hH.split z hz
    have e1 : form σ Y.J (a • H.x + H.ι *ᵥ u + t • H.y) H.y = a := by
      rw [form_add_left, form_add_left, form_smul_left, form_smul_left, hH.xy, hH.yy, (hH.orth u).2]; ring
    have e2 : -form σ Y.J (a • H.x + H.ι *ᵥ u + t • H.y) H.x = t := by
      rw [form_add_left, form_add_left, form_smul_left, form_smul_left, hH.xx, hyx, (hH.orth u).1]; ring
    refine ⟨by rw [e1]; exact ha, by rw [e2]; exact ht, fun b => ?_⟩
    rw [e2, form_smul_left, form_add_right, form_add_right, form_smul_right, form_smul_right, hH.xx, hH.xy, hxι]
    ring

  have h0 : H.𝔟 ≠ 0 := by
    intro h0
    let f : (Fin n → E) →ₗ[E] E :=
      { toFun := fun z => form σ Y.J z H.y
        map_add' := fun a b => form_add_left σ Y.J a b H.y
        map_smul' := fun t a => form_smul_left σ Y.J t a H.y }
    have hle : Submodule.span E (Y.L : Set (Fin n → E)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      intro z hz
      have := (hH.ideal _).2 (hco z hz).1
      rw [h0] at this
      exact (FractionalIdeal.mem_zero_iff _).1 this
    haveI := hY.lat
    rw [Submodule.IsLattice.span_eq_top] at hle
    have : f H.x = 0 := hle Submodule.mem_top
    change form σ Y.J H.x H.y = 0 at this
    rw [hH.xy] at this
    exact one_ne_zero this
  refine ⟨h0, fun w hw => ?_⟩
  set v : B.P := ⟨w.under (𝓞 F), hw⟩ with hv
  set τ := B.τ v with hτ
  have hβ := hY.bas v
  obtain ⟨hxL, hxp⟩ := col_prim hβ ⟨i₀, hi₀⟩ H.x fun r => (hH.bas v ⟨i₀, hi₀⟩).1 rfl r
  obtain ⟨hyL, hyp⟩ := col_prim hβ ⟨i₁, hi₁⟩ H.y fun r => (hH.bas v ⟨i₁, hi₁⟩).2.1 rfl r
  have hτs : ∀ a : E, ∀ z : Fin n → E, (fun i => τ ((a • z) i)) = fun i => τ a * τ (z i) := fun a z =>
    funext fun i => by simp

  have hxw : ∀ a : E, a • H.x ∈ Y.L → Valued.v (τ a) ≤ 1 := fun a ha =>
    hxp _ (hτs a H.x ▸ mem_splitLat_of_mem τ ha)
  have hyw : ∀ a : E, a • H.y ∈ Y.L → Valued.v (τ a) ≤ 1 := fun a ha =>
    hyp _ (hτs a H.y ▸ mem_splitLat_of_mem τ ha)

  have hxu : ∃ a : E, a • H.x ∈ Y.L ∧ 1 ≤ Valued.v (τ a) := by
    obtain ⟨a, ha, hle⟩ := exists_valued_le F E v.1 τ n Y.L (Y.J *ᵥ fun i => σ (H.y i)) {a | a • H.x ∈ Y.L}
      (by simp) (fun z hz => (hco z hz).1) _ hxL
    refine ⟨a, ha, le_of_eq_of_le ?_ hle⟩
    rw [map_dotProduct τ]
    change 1 = Valued.v (τ (form σ Y.J H.x H.y))
    rw [hH.xy, map_one, map_one]
  have hyu : ∃ a : E, a • H.y ∈ Y.L ∧ 1 ≤ Valued.v (τ a) := by
    obtain ⟨a, ha, hle⟩ := exists_valued_le F E v.1 τ n Y.L (-(Y.J *ᵥ fun i => σ (H.x i))) {a | a • H.y ∈ Y.L}
      (by simp) (fun z hz => by show (z ⬝ᵥ -(Y.J *ᵥ _)) • H.y ∈ Y.L; rw [dotProduct_neg]; exact (hco z hz).2.1) _ hyL
    refine ⟨a, ha, le_of_eq_of_le ?_ hle⟩
    rw [map_dotProduct τ, dotProduct_neg]
    change 1 = Valued.v (τ (-form σ Y.J H.y H.x))
    rw [hyx, neg_neg, map_one, map_one]

  have hwP : w.asIdeal ∈ v.1.asIdeal.primesOver (𝓞 E) := ⟨w.isPrime, ⟨rfl⟩⟩
  rw [primesOver_eq_split hB.cm τ] at hwP
  rcases hwP with hw1 | hw1
  · have hw2 : w = splitPrime τ := HeightOneSpectrum.ext hw1
    have hval : ∀ a : E, w.valuation E a = Valued.v (τ a) := fun a =>
      (congrArg (fun u : HeightOneSpectrum (𝓞 E) => u.valuation E a) hw2).trans (valued_apply_eq_valuation τ a).symm
    refine count_eq_zero_of_valuation h0 _ (fun a ha => ?_) ?_
    · rw [hval]; exact hxw a ((hH.ideal a).1 ha)
    · obtain ⟨a, ha, h1⟩ := hxu
      exact ⟨a, (hH.ideal a).2 ha, by rw [hval]; exact h1⟩
  · have hw2 : w = splitPrime (τ.comp σ) := HeightOneSpectrum.ext (Set.mem_singleton_iff.1 hw1)
    have hval : ∀ a : E, w.valuation E a = Valued.v (τ (σ a)) := fun a =>
      (congrArg (fun u : HeightOneSpectrum (𝓞 E) => u.valuation E a) hw2).trans (valued_apply_eq_valuation _ a).symm
    have hwP' : w.under (𝓞 F) ∈ B.P := hw
    refine count_eq_zero_of_valuation h0 _ (fun a ha => ?_) ?_
    · obtain ⟨t, ht, h1⟩ := hyu
      have hd := (hY.dual (a • H.x)).1 ((hH.ideal a).1 ha) (t • H.y) ht
      have e : form σ Y.J (a • H.x) (t • H.y) = a * σ t := by
        rw [form_smul_left, form_smul_right, hH.xy]; ring
      rw [e] at hd
      have h2 := codiff_le_one F E σ B hB w hwP' _ hd
      rw [hval, map_mul, hσ, map_mul, map_mul] at h2
      rw [hval]
      calc Valued.v (τ (σ a)) = Valued.v (τ (σ a)) * 1 := (mul_one _).symm
        _ ≤ Valued.v (τ (σ a)) * Valued.v (τ t) := mul_le_mul' le_rfl h1
        _ ≤ 1 := h2
    · obtain ⟨d, hd0, hd⟩ := exists_denom E n Y.L hY.lat.fg (-(Y.J *ᵥ fun i => σ (H.x i)))
      have hdt : ∀ t : E, t • H.y ∈ Y.L → IsIntegral ℤ ((d : E) * t) := fun t ht => by
        have := hd _ ht
        rw [dotProduct_neg] at this
        change IsIntegral ℤ ((d : E) * -form σ Y.J (t • H.y) H.x) at this
        rwa [form_smul_left, hyx, mul_neg_one, neg_neg] at this
      let σZ : E →ₐ[ℤ] E := (σ : E →+* E).toIntAlgHom
      have hd1 : RingOfIntegers.mapRingHom (σ : E →+* E) d ≠ 0 := fun h => hd0 (by
        have h' := congrArg (fun x : 𝓞 E => (x : E)) h
        simp at h'
        exact h')
      obtain ⟨s', hs'1, hs'2⟩ := exists_unit_mul_integral E w {u | ∃ t, t • H.y ∈ Y.L ∧ u = σ t}
        (RingOfIntegers.mapRingHom (σ : E →+* E) d) hd1 (by
          rintro _ ⟨t, ht, rfl⟩
          show IsIntegral ℤ (σ (d : E) * σ t)
          rw [← map_mul]
          exact (hdt t ht).map σZ) (by
          rintro _ ⟨t, ht, rfl⟩
          rw [hval, hσ]
          exact hyw t ht)
      refine ⟨s', (hH.ideal _).2 ((hY.dual _).2 fun z hz o => ?_), by rw [hs'1]⟩
      rw [(hco z hz).2.2]
      exact Algebra.isIntegral_trace ((RingOfIntegers.isIntegral_coe o).mul (hs'2 _ ⟨_, (hco z hz).2.1, rfl⟩))
