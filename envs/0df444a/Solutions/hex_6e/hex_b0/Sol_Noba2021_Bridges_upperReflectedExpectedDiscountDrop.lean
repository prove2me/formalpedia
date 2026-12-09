-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedExpectedDiscountDrop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:06:32.597476+00:00
-- url     : https://prove2.me/submissions/51949e65-5770-4d73-8023-cb4ed68f3ccb

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_85.hex_bf.Thm_Noba2021_Bridges_upperReflectedDiscountIntegrable
import Theorems.hex_e3.hex_43.Thm_Noba2021_Bridges_reflectedExitPairCoalescence
import Theorems.hex_af.hex_d7.Thm_Noba2021_Bridges_reflectedDiscountDropComparison
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a b x y : ℝ) (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) (hx : x ∈ Icc 0 a) (hxy : x ≤ y) :
    let R (z : ℝ) := ∫ ω, disc q (firstBelow (upper M a z) 0 ω) ∂P
    R x-R y ≤ phiDown M q b x-phiDown M q b y := by
  dsimp only
  let Z (z : ℝ) (t : ℝ≥0) (ω : Ω) := z+M.X t ω
  let U (v z : ℝ) := firstAbove (Z z) v
  let D (z : ℝ) := firstBelow (Z z) 0
  let C (z : ℝ) := firstBelow (upper M a z) 0
  let B (z : ℝ) (ω : Ω) := if D z ω < U b z ω then disc q (D z ω) else 0
  let V (z : ℝ) (ω : Ω) := disc q (C z ω)
  have hv (z : ℝ) : Integrable (V z) P :=
    Noba2021.Bridges.upperReflectedDiscountIntegrable M q a 0 z hq
  have hb (z : ℝ) : Integrable (B z) P := (Noba2021.Bridges.exitPayoffIntegrable M q b z hq.le).2
  have H : ∀ᵐ ω ∂P, V x ω - V y ω ≤ B x ω - B y ω := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have hC (z : ℝ) :
        C z ω = firstAbove (fun t (_ : Unit) => max (a-z)
          (LevyExtrema.SBA.runSup (fun t => M.X t ω) t)-M.X t ω) a () := by
      unfold C upper Kyprianou.Ch03.reflectedSup firstBelow firstAbove
      congr 1
      ext t
      constructor
      · rintro ⟨s,hs,h,rfl⟩
        exact ⟨s,hs,by linarith,rfl⟩
      · rintro ⟨s,hs,h,rfl⟩
        exact ⟨s,hs,by linarith,rfl⟩
    obtain ⟨_,hCY,hHit,hMiss⟩ := Noba2021.Bridges.reflectedExitPairCoalescence
      (fun t => M.X t ω) ho (congrFun M.levy.start_zero ω) a x y ha hx hxy
    dsimp only at hCY hHit hMiss
    have hZ (t : ℝ≥0) : Z x t ω ≤ Z y t ω := add_le_add hxy le_rfl
    have hD : D x ω ≤ D y ω :=
      (Noba2021.Bridges.strictPassageOrder (Z x) (Z y) ω 0 0 le_rfl hZ).2
    have hU : U a x ω ≤ U b x ω :=
      (Noba2021.Bridges.strictPassageOrder (Z x) (Z x) ω a b hab (fun _ => le_rfl)).1
    have hV : U b y ω ≤ U b x ω :=
      (Noba2021.Bridges.strictPassageOrder (Z x) (Z y) ω b b le_rfl hZ).1
    exact Noba2021.Bridges.reflectedDiscountDropComparison q hq.le (C x ω) (C y ω)
      (D x ω) (D y ω) (U a x ω) (U b x ω) (U b y ω) hD hU hV
      (fun h => ⟨(hC _).trans (hHit h),(hC _) ▸ hCY⟩)
      (fun h => (hC _).trans ((hMiss h).trans (hC _).symm))
  have J := integral_mono_ae ((hv x).sub (hv y)) ((hb x).sub (hb y)) H
  change (∫ ω, V x ω-V y ω ∂P) ≤ (∫ ω, B x ω-B y ω ∂P) at J
  rw [integral_sub (hv x) (hv y),integral_sub (hb x) (hb y)] at J
  exact J
