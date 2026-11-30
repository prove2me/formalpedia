-- Prove2me | solution 1 for LevelTowerAlt.prod_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:41.422139+00:00
-- url     : https://prove2.me/submissions/3c66708c-7258-4045-9b04-40a4c761992d

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_71.hex_2e.Thm_LevelTowerAlt_norm_eq_prod
import Theorems.hex_41.hex_63.Thm_LevelTowerAlt_cm_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) (d : 𝓞 E) :
    ∏ τ, Complex.normSq (σ τ d) = ((Algebra.norm ℤ d).natAbs : ℝ) := by
  have h := norm_eq_prod d
  rw [← Fintype.prod_bijective _ (cm_bij hσ) (fun x => Sum.elim σ (fun τ => (starRingEnd ℂ).comp (σ τ)) x d) _
    (fun _ => rfl), Fintype.prod_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply] at h
  rw [← Finset.prod_mul_distrib] at h
  simp only [Complex.mul_conj] at h
  rw [← Complex.ofReal_prod, ← Complex.ofReal_intCast] at h
  have hR : ((Algebra.norm ℤ d : ℤ) : ℝ) = ∏ τ, Complex.normSq (σ τ d) := Complex.ofReal_injective h
  have hnn : (0 : ℝ) ≤ ∏ τ, Complex.normSq (σ τ d) :=
    Finset.prod_nonneg fun τ _ => Complex.normSq_nonneg _
  rw [Nat.cast_natAbs, Int.cast_abs, hR, abs_of_nonneg hnn]
end LevelTowerAlt
