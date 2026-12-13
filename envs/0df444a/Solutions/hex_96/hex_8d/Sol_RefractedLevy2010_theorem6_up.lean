-- Prove2me | solution 1 for RefractedLevy2010.theorem6_up
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:29:56.167959+00:00
-- url     : https://prove2.me/submissions/fbb59aeb-df02-4b55-b6b9-c63f43cab8ca
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c0.hex_40.Thm_RefractedLevy2010_Bridges_upperDensityPositive
import Theorems.hex_19.hex_60.Thm_RefractedLevy2010_Bridges_upperDensityDiscountConvergence
import Theorems.hex_db.hex_ef.Thm_RefractedLevy2010_Bridges_discountRootConvergence
import Theorems.hex_97.hex_66.Thm_RefractedLevy2010_Bridges_occupationDiscountLimit
import Theorems.hex_ca.hex_0a.Thm_RefractedLevy2010_Bridges_occupationDensityDiscountLimitLocal
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p : ℝ) (hp : IsRoot X.ψ q p)
    (a : ℝ) (hx : x ≤ a) (hb : b ≤ a) :
    HasDensity P U q (upper U a) (upDensity W V δ b p a x) := by
  classical
  letI := X.isProbability
  by_cases hq0 : 0 < q
  · exact Bridges.upperDensityPositive X hcomplete δ b a x q hδ hx hb hq0 W V hW hV p hp U hU
  have he : q = 0 := le_antisymm (le_of_not_gt hq0) hq
  subst q
  let qn (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hpn0 (n : ℕ) : 0 < qn n := by dsimp only [qn]; positivity
  have hqn (n : ℕ) : 0 ≤ qn n ∧ qn n ≤ 1 :=
    ⟨(hpn0 n).le,(div_le_one (by positivity : 0 < (n : ℝ)+1)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hAnti : Antitone qn := by
    intro i j hij
    have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ)+1) (add_le_add_left hh 1)
  have hLim : Tendsto qn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Wn Vn pn rn hWn hVn hpn hrn hRoots using
    (fun n => RefractedLevy2010.scalePair X δ hδ (qn n) (hqn n).1)
  have hRoot := Bridges.discountRootConvergence X δ 0 hδ le_rfl qn (fun n => (hqn n).1) hLim p pn hp hpn
  obtain ⟨hPt,hBd⟩ := Bridges.upperDensityDiscountConvergence X δ b a x 0 1 p hδ le_rfl zero_le_one hb hx
    hp.1.1 qn pn hqn hLim hRoot W V hW hV Wn Vn hWn hVn
  have hD (n : ℕ) : HasDensity P U (qn n) (upper U a) (upDensity (Wn n) (Vn n) δ b (pn n) a x) :=
    Bridges.upperDensityPositive X hcomplete δ b a x (qn n) hδ hx hb (hpn0 n)
      (Wn n) (Vn n) (hWn n) (hVn n) (pn n) (hpn n) U hU
  have hTs := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 a).1
  have hTm := hTs.measurable.mono hTs.measurableSpace_le le_rfl
  exact Bridges.occupationDensityDiscountLimitLocal P U hU.2.1.1 (upper U a) hTm (fun _ => upper U a) 0 qn
    (fun n => upDensity (Wn n) (Vn n) δ b (pn n) a x) (upDensity W V δ b p a x) hD hPt hBd
    (fun B hB => Bridges.occupationDiscountLimit P U hU.2.1.1 (upper U a) hTm B hB 0 qn hAnti hLim)
