-- Prove2me | solution 1 for KLP2012.Bridges.signedSpectralDamping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:54:32.137466+00:00
-- url     : https://prove2.me/submissions/29689ce7-c908-4dc3-996e-859d8da77765

import Mathlib

open MeasureTheory Set
noncomputable section

theorem solution (μ : Measure ℝ) (g w : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hw : ∀ t ∈ Ioi (0:ℝ), 0 ≤ w t)
    (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hi : IntegrableOn (fun t => w t * g t) (Ioi (0:ℝ)) μ)
    (hj : IntegrableOn (fun t => Real.exp (-s*t) * (w t * g t)) (Ioi (0:ℝ)) μ)
    (hI : 0 ≤ ∫ t in Ioi (0:ℝ), w t * g t ∂μ) :
    0 ≤ ∫ t in Ioi (0:ℝ), Real.exp (-s*t) * (w t * g t) ∂μ := by
  classical
  by_cases hn : ∃ t ∈ Ioi (0:ℝ), g t < 0
  · obtain ⟨r,hr,hrg⟩ := hn
    let A := {t : ℝ | 0<t ∧ 0<g t}
    by_cases hA : A.Nonempty
    · have hBound : BddAbove A := by
        refine ⟨r, ?_⟩
        intro t ht
        by_contra! hrt
        have h := hg hr ht.1 hrt.le
        linarith [ht.2]
      let a := sSup A
      have hpt (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
          Real.exp (-s*a) * (w t * g t) ≤ Real.exp (-s*t) * (w t * g t) := by
        rcases lt_trichotomy (g t) 0 with hn | hz | hp
        · have hat : a ≤ t := by
            apply csSup_le hA
            intro u hu
            by_contra! htu
            have hh := hg ht hu.1 htu.le
            linarith [hu.2]
          have hex : Real.exp (-s*t) ≤ Real.exp (-s*a) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hat (by linarith))
          exact mul_le_mul_of_nonpos_right hex (mul_nonpos_of_nonneg_of_nonpos (hw t ht) hn.le)
        · simp [hz]
        · have hta : t ≤ a := le_csSup hBound ⟨ht,hp⟩
          have hex : Real.exp (-s*a) ≤ Real.exp (-s*t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hta (by linarith))
          exact mul_le_mul_of_nonneg_right hex (mul_nonneg (hw t ht) hp.le)
      have hcmp := integral_mono_ae (hi.const_mul (Real.exp (-s*a))) hj
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpt))
      rw [integral_const_mul] at hcmp
      exact (mul_nonneg (Real.exp_pos _).le hI).trans hcmp
    · have hnon : ∀ t ∈ Ioi (0:ℝ), w t * g t ≤ 0 := by
        intro t ht
        exact mul_nonpos_of_nonneg_of_nonpos (hw t ht)
          (le_of_not_gt (fun hh => hA ⟨t,ht,hh⟩))
      have hc : ∀ t ∈ Ioi (0:ℝ), w t * g t ≤ Real.exp (-s*t) * (w t * g t) := by
        intro t ht
        have hle : Real.exp (-s*t) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mem_Ioi.mp ht).le)
        simpa using mul_le_mul_of_nonpos_right hle (hnon t ht)
      exact hI.trans (integral_mono_ae hi hj
        ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hc)))
  · have hnon : ∀ t ∈ Ioi (0:ℝ), 0 ≤ Real.exp (-s*t) * (w t * g t) :=
      fun t ht => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw t ht) (le_of_not_gt (fun h=>hn ⟨t,ht,h⟩)))
    exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hnon))
