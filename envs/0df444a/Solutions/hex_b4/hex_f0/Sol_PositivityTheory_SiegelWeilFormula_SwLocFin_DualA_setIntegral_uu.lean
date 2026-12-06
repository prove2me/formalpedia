-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.setIntegral_uu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:40:24.651153+00:00
-- url     : https://prove2.me/submissions/1309101f-f35d-48ab-96cb-4659925afffa

import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Theorems.hex_f2.hex_44.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60
import Theorems.hex_8e.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_trPair
import Theorems.hex_94.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isClosed_setP
import Theorems.hex_2f.hex_83.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_ballH
import Theorems.hex_b3.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_psiV_trPair_add_left
import Theorems.hex_bc.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setIntegral_char_subgroup
import Theorems.hex_6b.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_uu_eq
import Theorems.hex_30.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV
import Theorems.hex_03.hex_14.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_norm_psiV
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
theorem solution (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (R : ℝ) (hR : 0 < R) :
    ∫ b in (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv =
      ((νv.real (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
        ∫ Y in setP σ J ψ v (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) T, Φv Y ∂μv := by
  have := h.sdH.1
  have := h.sdW.1
  set Λ := ballH v σ n R hR.le with hΛdef
  have hΛc : IsCompact (Λ : Set (HermR (Fv F v) σ n)) := isCompact_ballH v σ n R hR.le
  have hΛm : MeasurableSet (Λ : Set (HermR (Fv F v) σ n)) := hΛc.isClosed.measurableSet
  have hfin : νv (Λ : Set (HermR (Fv F v) σ n)) < ⊤ := hΛc.measure_lt_top
  haveI : IsFiniteMeasure (νv.restrict (Λ : Set (HermR (Fv F v) σ n))) := isFiniteMeasure_restrict.2 hfin.ne
  let f : HermR (Fv F v) σ n → (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ :=
    fun b Y => Φv Y * psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1))
  have hΦc : Continuous Φv := h.sb.1.continuous
  have hΦi : Integrable Φv μv := hΦc.integrable_of_hasCompactSupport h.sb.2
  have hψc := continuous_psiV (v := v) h.chr
  have hfc : Continuous (Function.uncurry f) :=
    (hΦc.comp continuous_snd).mul (hψc.comp (continuous_trPair (continuous_subtype_val.comp continuous_fst)
      (((continuous_gramR' σ J).comp continuous_snd).sub continuous_const)))
  have hint : Integrable (Function.uncurry f) ((νv.restrict (Λ : Set (HermR (Fv F v) σ n))).prod μv) := by
    refine Integrable.mono' ((integrable_const (1 : ℂ)).mul_prod hΦi).norm hfc.aestronglyMeasurable ?_
    filter_upwards with p
    simp [f, Function.uncurry, norm_psiV h.chr]
  have hPm : MeasurableSet (setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T) :=
    (isClosed_setP h.chr _ T).measurableSet
  calc ∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv
      = ∫ b in (Λ : Set (HermR (Fv F v) σ n)), ∫ Y, f b Y ∂μv ∂νv := by
        congr 1; funext b; exact uu_eq T b
    _ = ∫ Y, ∫ b in (Λ : Set (HermR (Fv F v) σ n)), f b Y ∂νv ∂μv := integral_integral_swap hint
    _ = ∫ Y, ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
          (setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T).indicator Φv Y ∂μv := by
        congr 1; funext Y
        simp only [f]
        rw [integral_const_mul, setIntegral_char_subgroup νv Λ hΛm
          (fun b => psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1)))
          (fun b b' => psiV_trPair_add_left ψ _ b b')]
        by_cases hP : ∀ b ∈ Λ, psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1)) = 1
        · rw [if_pos hP, Set.indicator_of_mem (show Y ∈ setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T from
            fun b hb => hP b hb)]
          ring
        · rw [if_neg hP, Set.indicator_of_notMem (show Y ∉ setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T from
            fun h' => hP fun b hb => h' b hb)]
          ring
    _ = ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
          ∫ Y in setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T, Φv Y ∂μv := by
        rw [integral_const_mul, integral_indicator hPm]
