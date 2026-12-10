-- Prove2me | solution 1 for Mata2024.Bridges.hresAsDrawdownOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:46:16.595081+00:00
-- url     : https://prove2.me/submissions/b1298a87-e89f-4594-830f-d54896354e5f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α a : ℝ) (ha : 0 ≤ a) (f : ℝ→ℝ) :
    let D (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω
    Hres M α a f a =
      ∫ ω, ∫ t in Ici (0:ℝ),
        if (t.toNNReal:WithTop ℝ≥0)<Noba2021.firstAbove D a ω
        then Real.exp (-α*t)*f (a-D t.toNNReal ω) else 0 ∂volume ∂P := by
  dsimp only
  unfold Hres occupation
  apply integral_congr_ae
  filter_upwards [M.levy.cadlag_ae] with ω ho
  let p (t : ℝ≥0) := M.X t ω
  let D (t : ℝ≥0) := LevyExtrema.SBA.runSup p t-p t
  have hp0 : p 0=0 := congrFun M.levy.start_zero ω
  have hD (t : ℝ≥0) : upper M a a t ω = a-D t := by
    have H := ((Noba2021.Bridges.runningSupForCadlag p ho hp0).2.1 t).2
    simpa only [upper,Kyprianou.Ch03.reflectedSup,sub_self,max_eq_right H,D,p]
  have hD0 : D 0=0 := by
    change sSup (p '' Icc 0 0)-p 0=0
    rw [Icc_self,image_singleton,csSup_singleton,sub_self]
  have hT : strictBelow (upper M a a) 0 ω =
      Noba2021.firstAbove (fun t w => LevyExtrema.SBA.runSup (fun u => M.X u w) t-M.X t w) a ω := by
    unfold strictBelow Noba2021.firstAbove
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      rw [hD] at ht
      have ht0 : 0<t := by
        by_contra hn
        rw [show t=0 from le_antisymm (le_of_not_gt hn) bot_le,hD0,sub_zero] at ht
        exact ha.not_gt ht
      exact ⟨t,ht0,sub_neg.mp ht,rfl⟩
    · rintro ⟨t,ht0,ht,rfl⟩
      exact ⟨t,by rw [hD]; exact sub_neg.mpr ht,rfl⟩
  simp only [hT,hD,D,p]
