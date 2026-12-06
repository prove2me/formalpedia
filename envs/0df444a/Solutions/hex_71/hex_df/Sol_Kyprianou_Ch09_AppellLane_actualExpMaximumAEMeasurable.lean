-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.actualExpMaximumAEMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:23:13.419079+00:00
-- url     : https://prove2.me/submissions/c9d16ebf-abe9-46af-b3b8-1cae9029a39f

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν)
    (hefin : ν {η | e η = ⊤} = 0)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ) (hG : Measurable G)
    (hGgeom : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t)) :
    AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν) := by
  have hXm (t : ℝ≥0) : Measurable (X t) := by
    have hFt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hFt.mono (F.le t) le_rfl
  have hXm' : Measurable (fun w t => X t w) := measurable_pi_lambda _ hXm
  have hPth : AEMeasurable (fun p : Ω × E => ((fun t => X t p.1), e p.2)) (P.prod ν) :=
    (hXm'.comp measurable_fst).aemeasurable.prodMk
      (he.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply (hG.comp_aemeasurable hPth).congr
  have hf : ∀ᵐ η ∂ν, e η ≠ ⊤ := by simpa only [ae_iff, not_not] using hefin
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX.1.cadlag_ae,
    Measure.quasiMeasurePreserving_snd.ae hf] with p hp hPfin
  have hBdd (t : ℝ≥0) : BddAbove ((fun s => X s p.1) '' Iic t) := by
    have hb := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun u => X u p.1) hp t
    convert hb using 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rcases h : e p.2 with _ | t
  · exact (hPfin h).elim
  · have hc : e p.2 = (t : WithTop ℝ≥0) := h
    change G ((fun s => X s p.1),e p.2) = Kyprianou.Ch09.B1.expMaximum X e p
    rw [Kyprianou.Ch09.B1.expMaximum, Kyprianou.Ch09.B1.pathSupAt, hc,
      hGgeom (fun u => X u p.1) (by rw [hX.1.start_zero]) (fun u => (hp u).1) hBdd]
    have he : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Iic t :=
      Set.ext fun _ => WithTop.coe_le_coe
    rw [he]
