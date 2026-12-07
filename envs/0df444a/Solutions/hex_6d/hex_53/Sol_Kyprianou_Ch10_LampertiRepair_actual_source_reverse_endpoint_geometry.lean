-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:48:32.553978+00:00
-- url     : https://prove2.me/submissions/320b42da-090d-465c-8dfb-75bf2420d2d9

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_29.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_population_absorption_for_source
import Theorems.hex_21.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_has_no_negative_physical_jumps
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_original_csbp_cannot_jump_away_from_zero_left_limit
import Theorems.hex_34.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_positive_finite_population_before_endpoints_has_compact_band
import Theorems.hex_c6.hex_20.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_population_classifies_both_terminal_marks
import Theorems.hex_70.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_initial_readout
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) :
    let A (w : Ω) := Clock.occupation Y.process w
    let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
    let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
    let Z (w : Ω) : Bool := !decide (e w ≠ ⊤ ∧ Y.process (e w).toNNReal w = ⊤)
    let U (t : Time) (w : Ω) :=
      let θ := Clock.inverse (A w) (t : Mass)
      if θ = ⊤ then 0 else Y.process θ.toNNReal w
    ∀ᵐ w ∂Y.law x, U 0 w = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → U t w ≠ 0 ∧ U t w ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → U t w = if Z w then 0 else ⊤) := by
  classical
  letI := Y.probability x
  have hC : StageDPathwise.HasAlmostSureCadlag Y :=
    ⟨fun z => (hY z).mono (fun _ hw => hw.1),fun z => (hY z).mono (fun _ hw => hw.2)⟩
  have hAbs := Kyprianou.Ch10.LampertiRepair.population_absorption_for_source Y hB hM hC T hID x
  have hDown := Kyprianou.Ch10.LampertiRepair.original_csbp_has_no_negative_physical_jumps Y hM hY T hID x
  have hZ := Kyprianou.Ch10.LampertiRepair.original_csbp_cannot_jump_away_from_zero_left_limit Y hB hM hY T hID x
  obtain ⟨H,hH,hHExact⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hStart : ∀ᵐ w ∂Y.law x, Y.process 0 w = (x : Mass) :=
    (mem_ae_iff_prob_eq_one (Y.measurable_coordinate 0 (measurableSet_singleton _))).mpr (Y.starts_at x)
  dsimp only
  filter_upwards [hY x,hAbs,hDown,hZ,hHExact x,hStart] with w hw hA hD hZero hH' hs
  have hMeas : Measurable (fun t : Time => Y.process t w) := by
    have H' := hH.comp (measurable_id.prodMk (measurable_const (a := w)))
    convert H' using 1
    funext t
    exact (hH' t).symm
  have hBand (t : Time) (ht : ∀ s ≤ t, Y.process s w ≠ 0 ∧ Y.process s w ≠ ⊤) :
      ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ s ≤ t, (d : Mass) ≤ Y.process s w ∧ Y.process s w ≤ (D : Mass) := by
    obtain ⟨d,D,hd,hBounds⟩ := Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band
      (fun t => Y.process t w) t (fun s hs =>
        ⟨bot_lt_iff_ne_bot.mpr (ht s hs.2).1,lt_top_iff_ne_top.mpr (ht s hs.2).2⟩) hw.1 hw.2 hD hZero
    have h0 := hBounds 0 ⟨zero_le,zero_le⟩
    exact ⟨d,D,hd,ENNReal.coe_le_coe.mp (h0.1.trans h0.2).le,
      fun s hs' => ⟨(hBounds s ⟨zero_le,hs'⟩).1.le,(hBounds s ⟨zero_le,hs'⟩).2.le⟩⟩
  have hAbs' (s t : Time) (hst : s ≤ t) (h : Y.process s w = 0 ∨ Y.process s w = ⊤) :
      Y.process t w = Y.process s w := by
    rcases h with h | h
    · exact ((hA s t hst).1 h).trans h.symm
    · exact ((hA s t hst).2 h).trans h.symm
  obtain ⟨hBefore,hEnd,_⟩ := Kyprianou.Ch10.LampertiRepair.actual_reverse_population_classifies_both_terminal_marks
    Y.process w hMeas hw.1 hAbs' hBand
  obtain ⟨h0,_⟩ := Kyprianou.Ch10.LampertiRepair.actual_reverse_initial_readout Y.process w x hx hs (hw.1 0)
  refine ⟨?_,hBefore,?_⟩
  · simp only [ENNReal.coe_zero,h0]
    simpa using hs
  · intro t ht
    let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
    let d : Prop := e ≠ ⊤ ∧ Y.process e.toNNReal w = ⊤
    have E := hEnd t ht
    let θ := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    change (if θ = ⊤ then 0 else Y.process θ.toNNReal w) = if (!decide d) then 0 else ⊤
    have E' : (if θ = ⊤ then 0 else Y.process θ.toNNReal w) = if d then ⊤ else 0 := E
    rw [E']
    by_cases h : d <;> simp [h]
