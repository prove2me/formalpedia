-- Prove2me | solution 1 for GlobalTheory.T.finiteAdeleVector_annihilators_compact_open_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:14:17.67263+00:00
-- url     : https://prove2.me/submissions/7760821e-62f9-4e68-884a-a281c9b0fd79

import Mathlib
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasisStatement
import Theorems.hex_2a.hex_79.Thm_GlobalTheory_SWQ_FinAnnih_Bd_single
import Theorems.hex_78.hex_1e.Thm_GlobalTheory_SWQ_FinAnnih_annihilator_mem_nhds
import Theorems.hex_55.hex_1d.Thm_GlobalTheory_SWQ_FinAnnih_basis_nhds
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_SWQ_FinAnnih_continuous_Bd
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_SWQ_FinAnnih_continuous_chiF
import Theorems.hex_f0.hex_2e.Thm_GlobalTheory_SWQ_FinAnnih_exists_nat_mul_mem
import Theorems.hex_37.hex_1a.Thm_GlobalTheory_SWQ_FinAnnih_exists_nat_smul_mem
import Theorems.hex_cb.hex_5f.Thm_GlobalTheory_SWQ_FinAnnih_isCompact_intAd
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SWQ_FinAnnih_mul_singleV
import Theorems.hex_29.hex_c5.Thm_GlobalTheory_SWQ_FinAnnih_natCast_eq_algebraMap
import Theorems.hex_c6.hex_3a.Thm_GlobalTheory_SWQ_FinAnnih_singleV_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
theorem isCompact_annihilator {N : ℕ} (ψ : AddChar (AF F) ℂ) [IsTotallyReal F] (hψ : IsCharAF F ψ)
    (a : Fin N → F) (ha : ∀ l, a l ≠ 0) (L : AddSubgroup (Fin N → Af F)) (hLo : IsOpen (L : Set (Fin N → Af F))) :
    IsCompact {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} := by
  obtain ⟨n, hn, hnL⟩ := exists_nat_smul_mem (L : Set (Fin N → Af F)) (hLo.mem_nhds L.zero_mem)
  obtain ⟨d, hd, hdD⟩ := exists_nat_mul_mem ψ hψ
  have hcl : IsClosed {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} := by
    have e : {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} =
        ⋂ y ∈ (L : Set (Fin N → Af F)), {u | chiF ψ (Bd (Af F) a u y) = 1} := by
      ext u; simp [chiF]
    rw [e]
    exact isClosed_biInter fun y _ =>
      isClosed_eq ((continuous_chiF ψ hψ.1).comp (continuous_Bd a y)) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun l =>
    (isCompact_intAd (F := F)).image (continuous_const_mul (algebraMap F (Af F) ((2 * a l * n * d)⁻¹)))) hcl ?_
  intro u hu l _
  set x := algebraMap F (Af F) (2 * a l * n) * u l with hxdef
  have hx : ∀ v, ∀ t ∈ v.adicCompletionIntegers F, psiV F ψ v (evalV F v x * t) = 1 := by
    intro v t ht
    have hy : (Pi.single l ((n : Af F) * singleV F v t) : Fin N → Af F) ∈ L := by
      have e : (Pi.single l ((n : Af F) * singleV F v t) : Fin N → Af F) =
          (n : Af F) • (Pi.single l (singleV F v t) : Fin N → Af F) := by
        funext l'
        rcases eq_or_ne l' l with rfl | h
        · simp
        · simp [Pi.single_eq_of_ne h]
      rw [e]
      refine hnL _ fun l' => ?_
      rcases eq_or_ne l' l with rfl | h
      · rw [Pi.single_eq_same]; exact singleV_mem v t ht
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _
    have hB : Bd (Af F) a u (Pi.single l ((n : Af F) * singleV F v t)) = singleV F v (evalV F v x * t) := by
      have e2 : algebraMap F (Af F) (2 * a l * n) = algebraMap F (Af F) (2 * a l) * (n : Af F) := by
        rw [map_mul, natCast_eq_algebraMap]
      rw [Bd_single, ← mul_singleV, hxdef, e2]
      ring
    have := hu _ hy
    rw [hB] at this
    exact this
  refine ⟨_, hdD x hx, ?_⟩
  show algebraMap F (Af F) ((2 * a l * n * d)⁻¹) * ((d : Af F) * x) = u l
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hal := ha l
  have e : (2 * a l * n * d)⁻¹ * (d : F) * (2 * a l * n) = 1 := by
    field_simp
  rw [hxdef, ← mul_assoc, ← mul_assoc, natCast_eq_algebraMap d, ← map_mul, ← map_mul, e, map_one, one_mul]
end GlobalTheory.SWQ.FinAnnih
end
end
section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.SWQ
theorem finite_annihilators : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ)
    (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a →
    (∀ L : AddSubgroup (Fin N → Af F), IsOpen (L : Set (Fin N → Af F)) →
      IsCompact {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1}) ∧
    (∀ K : Set (Fin N → Af F), IsCompact K →
      {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0) ∧
    ∀ U ∈ 𝓝 (0 : Fin N → Af F), ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧
      IsCompact (L : Set (Af F)) ∧ ∀ u : Fin N → Af F, (∀ l, u l ∈ L) → u ∈ U := by
  intro F _ _ N ψ lam ν a hC
  obtain ⟨hTR, hψ, -, -, ha⟩ := hC
  haveI : IsTotallyReal F := hTR
  exact ⟨fun L hL => FinAnnih.isCompact_annihilator ψ hψ a ha L hL,
    fun K hK => FinAnnih.annihilator_mem_nhds ψ hψ.1 a K hK,
    fun U hU => FinAnnih.basis_nhds U hU⟩
end GlobalTheory.SWQ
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
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ) (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a → (∀ L : AddSubgroup (Fin N → Af F), IsOpen (L : Set (Fin N → Af F)) → IsCompact {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1}) ∧ (∀ K : Set (Fin N → Af F), IsCompact K → {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0) ∧ ∀ U ∈ 𝓝 (0 : Fin N → Af F), ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧ IsCompact (L : Set (Af F)) ∧ ∀ u : Fin N → Af F, (∀ l, u l ∈ L) → u ∈ U := by
  first | exact @GlobalTheory.SWQ.finite_annihilators | exact GlobalTheory.SWQ.finite_annihilators | (intros; apply GlobalTheory.SWQ.finite_annihilators <;> assumption)
