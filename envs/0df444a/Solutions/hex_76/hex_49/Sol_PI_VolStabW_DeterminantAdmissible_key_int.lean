-- Prove2me | solution 1 for PI.VolStabW.DeterminantAdmissible.key_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:30:27.153163+00:00
-- url     : https://prove2.me/submissions/e543143a-da10-4fe0-a446-03ab6261d125

import Mathlib
import Definitions.hex_48.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmB
import Definitions.hex_14.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmC
import Theorems.hex_bd.hex_4e.Thm_PI_VolStabW_DeterminantAdmissible_isSB_locBox
import Theorems.hex_26.hex_eb.Thm_PI_VolStabW_DeterminantAdmissible_locBox_eq_latV
import Theorems.hex_fa.hex_fb.Thm_PI_VolStabW_DeterminantAdmissible_finprod_locBox
import Theorems.hex_a3.hex_b7.Thm_PI_VolStabW_DeterminantAdmissible_psiH_fst
import Theorems.hex_e7.hex_9a.Thm_PI_VolStabW_DeterminantAdmissible_psiH_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW PI.VolStabW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  PI.VolStabW.PositiveNearLattice MeasurableSpace PI.VolFromSW PI.VolStabW
open scoped TensorProduct ENNReal RestrictedProduct CompactlySupported
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {a M : ℕ}
namespace PI.VolStabW.DeterminantAdmissible
theorem _root_.solution (ν1 ν2 : Measure (Fin a → Fin M → AF F ⊗[F] E))
    (h : ∀ Φ, IsAdm F E Φ → ∫ X, Φ X ∂ν1 = ∫ X, Φ X ∂ν2)
    {D : Fin a × Fin M × Fin (Module.finrank F E) → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)}
    (hD : IsBoxD D) (f : C_c(Fin a × Fin M × Fin (Module.finrank F E) → Ainf F, ℝ)) :
    ∫ X, f (psiH F E a M X).1 * (boxS D).indicator (fun _ => (1 : ℝ)) (psiH F E a M X).2 ∂ν1 =
      ∫ X, f (psiH F E a M X).1 * (boxS D).indicator (fun _ => (1 : ℝ)) (psiH F E a M X).2 ∂ν2 := by
  classical
  let b := Module.finBasis F E
  let Φinf : (Fin a → Fin M → Ainf F ⊗[F] E) → ℂ := fun Y => ((f (crdH b (Ainf F) Y) : ℝ) : ℂ)
  let Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin a → Fin M → Fv F v ⊗[F] E) → ℂ :=
    fun v => (locBox b D v).indicator 1
  let Φf : (Fin a → Fin M → Af F ⊗[F] E) → ℂ := fun W => ∏ᶠ v, Φv v (projV v W)
  let Φ : (Fin a → Fin M → AF F ⊗[F] E) → ℂ := fun X => Φinf (projInf X) * Φf (projFin X)
  have hadm : IsAdm F E Φ := by
    refine ⟨_, b, Φinf, Φf, Φv, ?_, ?_, ⟨fun v => isSB_locBox hD v, ?_, fun _ => rfl⟩, fun _ => rfl⟩
    · exact Complex.continuous_ofReal.comp (f.continuous.comp (crdH b (Ainf F)).continuous)
    · exact (f.hasCompactSupport.comp_homeomorph (crdH b (Ainf F))).comp_left Complex.ofReal_zero
    · filter_upwards [hD.2] with v hv
      exact congrArg (fun s => s.indicator (1 : (Fin a → Fin M → Fv F v ⊗[F] E) → ℂ)) (locBox_eq_latV v hv)
  have hΦ : ∀ X, Φ X = ((f (psiH F E a M X).1 *
      (boxS D).indicator (fun _ => (1 : ℝ)) (psiH F E a M X).2 : ℝ) : ℂ) := by
    intro X
    have e2 : Φf (projFin X) = (boxS D).indicator 1 ((psiH F E a M X).2) := by
      rw [psiH_snd]
      exact finprod_locBox hD (projFin X)
    simp only [Φ, e2, psiH_fst, Φinf, b]
    rw [Complex.ofReal_mul]
    congr 1
    by_cases hq : (psiH F E a M X).2 ∈ boxS D
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
      simp
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      simp
  have := h Φ hadm
  simp only [hΦ] at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this
end PI.VolStabW.DeterminantAdmissible
