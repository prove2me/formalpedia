-- Prove2me | solution 1 for GlobalTheory.T.isSmoothAutomorphicFunction_compactFamily_average
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:19:17.417657+00:00
-- url     : https://prove2.me/submissions/e1a4de5a-558e-4ce8-ad9b-4be6cba8847b

import Mathlib
import Definitions.hex_b2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverage
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_d1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSmoothAutomorphicFunctionCompactFamilyAverageStatement
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_CuspLie_isAutFunSm_Rder
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_Mem_AutSpace_linOnSm_gelf
import Theorems.hex_37.hex_97.Thm_GlobalTheory_Mem_AutSpace_mem_AFs_iff
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_1f.hex_84.Thm_GlobalTheory_Mem_RealTranslate_gelf_rTr
import Theorems.hex_6c.hex_4c.Thm_GlobalTheory_Mem_RealTranslate_isRealPt_atTau
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_a5.hex_2b.Thm_GlobalTheory_RealAverage_continuous_normInf_atTau
import Theorems.hex_d5.hex_d3.Thm_GlobalTheory_RealAverage_famSpan_Rder
import Theorems.hex_34.hex_ef.Thm_GlobalTheory_RealAverage_famSpan_cont
import Theorems.hex_cc.hex_88.Thm_GlobalTheory_RealAverage_famSpan_sm
import Theorems.hex_4a.hex_b5.Thm_GlobalTheory_RealAverage_famSpan_words
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_RealAverage_growN_Rder
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_RealAverage_integrable_avg
import Theorems.hex_b9.hex_f2.Thm_GlobalTheory_RealAverage_isAutFunSm_gelf
import Theorems.hex_5b.hex_a1.Thm_GlobalTheory_T_compactAverage_smoothFamily_closedUnderDerivatives
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_T_normInf_submultiplicative_le_adelicHeight
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RealAverage
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {τ : D.what₂.Tau}
  {K : Type} [TopologicalSpace K] {κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ}
theorem famSpan_growth [CompactSpace K] (hθ : IsInfFam θ) (hκ : Continuous κ)
    (hU : ∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (N : ℕ) :
    ∀ F ∈ famSpan θ V τ κ (growN θ V N), ∀ x, ∃ C, ∀ k, ∀ g ∈ GinfC V, ‖F k (x * g)‖ ≤ C * normInf θ V g ^ N := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨c, hc, ψ, hψ, rfl⟩ := hF
    intro x
    obtain ⟨C', hC'⟩ := hψ.2 [] (by simp) x
    set Mc := ‖(⟨c, hc⟩ : C(K, ℂ))‖
    set Mh := ‖(⟨_, continuous_normInf_atTau hθ hκ hU⟩ : C(K, ℝ))‖
    refine ⟨Mc * (|C'| * Mh ^ N), fun k g hg => ?_⟩
    have h1 : ‖c k‖ ≤ Mc := ContinuousMap.norm_coe_le_norm (⟨c, hc⟩ : C(K, ℂ)) k
    have h2 : normInf θ V (atTau θ V τ (κ k)) ≤ Mh := by
      have := ContinuousMap.norm_coe_le_norm (⟨_, continuous_normInf_atTau hθ hκ hU⟩ : C(K, ℝ)) k
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using this)
    have h3 := hC' (g * atTau θ V τ (κ k)) (mul_mem hg (atTau_mem (θ := θ) V τ (κ k)))
    simp only [List.foldr_nil] at h3
    have h4 : normInf θ V (g * atTau θ V τ (κ k)) ^ N ≤ (normInf θ V g * Mh) ^ N :=
      pow_le_pow_left₀ (normInf_nonneg _)
        (((GlobalTheory.T.normInf_submultiplicative_le_adelicHeight D θ V).1 _ _).trans (mul_le_mul_of_nonneg_left h2 (normInf_nonneg _))) N
    have h5 : ‖ψ (x * g * atTau θ V τ (κ k))‖ ≤ |C'| * (Mh ^ N * normInf θ V g ^ N) := by
      rw [mul_assoc x]
      refine h3.trans (mul_le_mul (le_abs_self _) ?_ (pow_nonneg (normInf_nonneg _) _) (abs_nonneg _))
      rw [← mul_pow, mul_comm Mh]
      exact h4
    calc ‖c k * ψ (x * g * atTau θ V τ (κ k))‖ = ‖c k‖ * ‖ψ (x * g * atTau θ V τ (κ k))‖ := norm_mul _ _
      _ ≤ Mc * (|C'| * (Mh ^ N * normInf θ V g ^ N)) := mul_le_mul h1 h5 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = Mc * (|C'| * Mh ^ N) * normInf θ V g ^ N := by ring
  | zero => exact fun x => ⟨0, fun k g _ => by simp⟩
  | add F G _ _ hF hG =>
    intro x
    obtain ⟨C1, hC1⟩ := hF x
    obtain ⟨C2, hC2⟩ := hG x
    refine ⟨|C1| + |C2|, fun k g hg => ?_⟩
    have h0 := pow_nonneg (normInf_nonneg (θ := θ) g) N
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hC1 k g hg).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0))
      ((hC2 k g hg).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)))
  | smul a F _ hF =>
    intro x
    obtain ⟨C, hC⟩ := hF x
    refine ⟨‖a‖ * C, fun k g hg => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k g hg) (norm_nonneg a)
end GlobalTheory.RealAverage
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RealAverage
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {τ : D.what₂.Tau}
  {K : Type} [TopologicalSpace K] {κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ}
theorem isAutFunSm_average : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam (D := D) θ →
    ∀ (V : HSp D) (τ : D.what₂.Tau) (K : Type) [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ), Continuous κ →
    (∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) → ∀ e : K → ℂ, Continuous e → ∀ φ : GA D V → ℂ, IsAutFunSm θ V φ →
    IsAutFunSm θ V (fun x => ∫ k, e k * φ (x * atTau θ V τ (κ k)) ∂μ) := by
  intro D θ hθ V τ K _ _ _ _ μ _ κ hκ hU e he φ hφ
  set 𝒟 : Set (GA D V → ℂ) := {ψ | IsAutFunSm θ V ψ}
  have h𝒟 : ∀ ψ ∈ 𝒟, IsAutFunSm θ V ψ := fun _ h => h
  have hR : ∀ ψ ∈ 𝒟, ∀ τ' X, X ∈ lieAt V τ' → Rder θ V τ' X ψ ∈ 𝒟 :=
    fun _ h _ _ hX => GlobalTheory.CuspLie.isAutFunSm_Rder hθ hX h
  have FAM := fun ψ (h : IsAutFunSm θ V ψ) => GlobalTheory.T.compactAverage_smoothFamily_closedUnderDerivatives D θ hθ V K μ (famSpan θ V τ κ 𝒟)
    (famSpan_cont hθ hκ hU h𝒟) (famSpan_sm hθ hU h𝒟) (famSpan_Rder hθ hκ hU h𝒟 hR)
    (fun k x => e k * ψ (x * atTau θ V τ (κ k))) (Submodule.subset_span ⟨e, he, ψ, h, rfl⟩)
  have F0 := FAM φ hφ
  refine { left := fun γ hγ g => ?_, level := ?_, cont := F0.1, smooth := F0.2.1, zfin := ?_, growth := ?_ }
  · show ∫ k, e k * φ (γ * g * atTau θ V τ (κ k)) ∂μ = ∫ k, e k * φ (g * atTau θ V τ (κ k)) ∂μ
    congr 1
    funext k
    rw [mul_assoc, hφ.left γ hγ]
  · obtain ⟨U, hUo, hk⟩ := hφ.level
    refine ⟨U, hUo, fun u hu hf g => ?_⟩
    show ∫ k, e k * φ (g * u * atTau θ V τ (κ k)) ∂μ = ∫ k, e k * φ (g * atTau θ V τ (κ k)) ∂μ
    congr 1
    funext k
    rw [mul_assoc, ← comm_of_mem V (atTau_mem (θ := θ) V τ (κ k)) hf, ← mul_assoc, hk u hu hf]
  · obtain ⟨W, hWf, hm, hs⟩ := hφ.zfin
    let A : GlobalTheory.Mem.Th.AFs θ V →ₗ[ℂ] (GA D V → ℂ) :=
      { toFun := fun ψ x => ∫ k, e k * ψ.1 (x * atTau θ V τ (κ k)) ∂μ
        map_add' := fun ψ ψ' => by
          funext x
          have c1 := ((mem_AFs_iff D θ hθ V _).1 ψ.2).cont
          have c2 := ((mem_AFs_iff D θ hθ V _).1 ψ'.2).cont
          simp only [Submodule.coe_add, Pi.add_apply, mul_add]
          exact integral_add (integrable_avg μ hθ hκ hU he c1 x) (integrable_avg μ hθ hκ hU he c2 x)
        map_smul' := fun c ψ => by
          funext x
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
          exact integral_const_mul c _ }
    let Wa : Submodule ℂ (GlobalTheory.Mem.Th.AFs θ V) := W.comap (GlobalTheory.Mem.Th.AFs θ V).subtype
    haveI : FiniteDimensional ℂ Wa := Module.Finite.of_injective
      (((GlobalTheory.Mem.Th.AFs θ V).subtype.comp Wa.subtype).codRestrict W fun x => x.2)
      fun a b hab => by
        have h := congrArg (fun z : W => (z : GA D V → ℂ)) hab
        exact Subtype.val_injective (Subtype.val_injective h)
    refine ⟨Wa.map A, Module.Finite.map Wa A,
      Submodule.mem_map.2 ⟨⟨φ, (mem_AFs_iff D θ hθ V φ).2 hφ⟩, hm, rfl⟩, fun τ' j f hf => ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.1 hf
    have hψs := (mem_AFs_iff D θ hθ V _).1 ψ.2
    refine Submodule.mem_map.2 ⟨⟨gelf θ V τ' j ψ.1, (mem_AFs_iff D θ hθ V _).2 (isAutFunSm_gelf hθ τ' j hψs)⟩,
      hs τ' j _ hψ, ?_⟩
    have G := (FAM ψ.1 hψs).2.2.2 τ' j
    show (fun x => ∫ k, e k * gelf θ V τ' j ψ.1 (x * atTau θ V τ (κ k)) ∂μ) =
      gelf θ V τ' j (fun x => ∫ k, e k * ψ.1 (x * atTau θ V τ (κ k)) ∂μ)
    rw [G]
    funext x
    congr 1
    funext k
    have e1 : (fun x => e k * ψ.1 (x * atTau θ V τ (κ k))) = e k • rTr V (atTau θ V τ (κ k)) ψ.1 := rfl
    rw [e1, (linOnSm_gelf τ' j).smul, gelf_rTr hθ (isRealPt_atTau hθ τ (hU k)) τ' j hψs.smooth]
    rfl
  · obtain ⟨N, hN⟩ := hφ.growth
    have h𝒟N : ∀ ψ ∈ growN θ V N, IsAutFunSm θ V ψ := fun _ h => h.1
    have hRN := growN_Rder (V := V) hθ N
    have hF0 : (fun k x => e k * φ (x * atTau θ V τ (κ k))) ∈ famSpan θ V τ κ (growN θ V N) :=
      Submodule.subset_span ⟨e, he, φ, ⟨hφ, hN⟩, rfl⟩
    have FN := GlobalTheory.T.compactAverage_smoothFamily_closedUnderDerivatives D θ hθ V K μ (famSpan θ V τ κ (growN θ V N))
      (famSpan_cont hθ hκ hU h𝒟N) (famSpan_sm hθ hU h𝒟N) (famSpan_Rder hθ hκ hU h𝒟N hRN) _ hF0
    refine ⟨N, fun l hl x => ?_⟩
    rw [FN.2.2.1 l hl]
    obtain ⟨C, hC⟩ := famSpan_growth hθ hκ hU N _ (famSpan_words hθ hκ hU h𝒟N hRN hF0 l hl) x
    refine ⟨C * μ.real Set.univ, fun g hg => ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun k => hC k g hg)
    calc _ ≤ _ := this
      _ = _ := by ring
end GlobalTheory.RealAverage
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam (D := D) θ → ∀ (V : HSp D) (τ : D.what₂.Tau) (K : Type) [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (κ : K → Matrix (Fin V.rank) (Fin V.rank) ℂ), Continuous κ → (∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) → ∀ e : K → ℂ, Continuous e → ∀ φ : GA D V → ℂ, IsAutFunSm θ V φ → IsAutFunSm θ V (fun x => ∫ k, e k * φ (x * atTau θ V τ (κ k)) ∂μ) := by
  first | exact @GlobalTheory.RealAverage.isAutFunSm_average | exact GlobalTheory.RealAverage.isAutFunSm_average | (intros; apply GlobalTheory.RealAverage.isAutFunSm_average <;> assumption)
