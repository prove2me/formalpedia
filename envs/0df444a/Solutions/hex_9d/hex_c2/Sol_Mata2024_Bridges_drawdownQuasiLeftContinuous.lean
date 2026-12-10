-- Prove2me | solution 1 for Mata2024.Bridges.drawdownQuasiLeftContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:08:50.474202+00:00
-- url     : https://prove2.me/submissions/495b25ee-91f4-4c9f-b406-b4b27b5b35e0

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_04.hex_ab.Thm_Noba2021_Bridges_runningSupAlongLeftSequence
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (Y : ℝ≥0 → Ω → ℝ)
    (he : ∀ᵐ ω ∂P, ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω)
    (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0)
    (hT : IsStoppingTime F T) (hTn : ∀ n, IsStoppingTime F (Tn n))
    (hmo : ∀ ω, Monotone (fun n => Tn n ω))
    (hlim : ∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) :
    ∀ᵐ ω ∂P, T ω ≠ ⊤ →
      Tendsto (fun n => Y ((Tn n ω).untopD 0) ω) atTop (𝓝 (Y ((T ω).untopD 0) ω)) := by
  let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => M.X t ω)
  have sup (ω : Ω) (hω : IsCadlag (fun t => M.X t ω)) :
      Monotone (S ω) ∧ (∀ t, 0 ≤ S ω t) := by
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hω
      (congrFun M.levy.start_zero ω)
    exact ⟨H.1,fun t => (H.2.1 t).2⟩
  have E (ω : Ω) (hω : IsCadlag (fun t => M.X t ω))
      (ho : ∀ t, Y t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω) (t : ℝ≥0) :
      Y t ω = S ω t-M.X t ω := by
    rw [ho t,Kyprianou.Ch03.reflectedSup]
    exact congrArg (fun z : ℝ => z-M.X t ω) (max_eq_right ((sup ω hω).2 t))
  have witness (u : WithTop ℝ≥0) (hu : u ≠ ⊤) :
      u = ((u.untopD (0:ℝ≥0):ℝ≥0):WithTop ℝ≥0) := by
    cases u with
    | top => exact (hu rfl).elim
    | coe r => simp only [WithTop.untopD_coe]
  have hQL := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F M.X M.levy M.natural
    T Tn (fun ω => (T ω).untopD 0) (fun n ω => (Tn n ω).untopD 0)
    (fun ω hw => witness _ (bne_iff_ne.mp hw)) (fun n ω hw => witness _ (bne_iff_ne.mp hw))
    hT hTn (Eventually.of_forall hmo) (Eventually.of_forall hlim)).1
  filter_upwards [hQL,M.levy.cadlag_ae,he] with ω ho hω hEq hf
  let s : ℝ≥0 := (T ω).untopD 0
  let sn (n : ℕ) : ℝ≥0 := (Tn n ω).untopD 0
  have hle (n : ℕ) : Tn n ω ≤ T ω := by
    exact ge_of_tendsto (hlim ω) ((eventually_ge_atTop n).mono fun _ hj => hmo ω hj)
  have hfin (n : ℕ) : Tn n ω ≠ ⊤ := ne_top_of_le_ne_top hf (hle n)
  have hs (n : ℕ) : sn n ≤ s := by
    apply WithTop.coe_le_coe.mp
    have hh := hle n
    conv at hh => lhs; rw [witness _ (hfin n)]
    conv at hh => rhs; rw [witness _ hf]
    exact hh
  have hsLim : Tendsto sn atTop (𝓝 s) := by
    have hh := (ENNReal.tendsto_toNNReal (a := (T ω : ℝ≥0∞)) hf).comp (hlim ω)
    exact hh
  have hXlim : Tendsto (fun n => M.X (sn n) ω) atTop (𝓝 (M.X s ω)) :=
    ho (bne_iff_ne.mpr hf)
  obtain ⟨B,hB₀,hBound⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) hω s
  have hBd : BddAbove ((fun t => M.X t ω) '' Icc 0 s) :=
    ⟨B,fun _ ⟨t,ht,htx⟩ => htx ▸ (le_abs_self _).trans (hBound t ht.2)⟩
  have hSlim := Noba2021.Bridges.runningSupAlongLeftSequence (fun t => M.X t ω) s sn hs hsLim hXlim hBd
  change Tendsto (fun n => Y (sn n) ω) atTop (𝓝 (Y s ω))
  simp only [E ω hω hEq]
  exact hSlim.sub hXlim
