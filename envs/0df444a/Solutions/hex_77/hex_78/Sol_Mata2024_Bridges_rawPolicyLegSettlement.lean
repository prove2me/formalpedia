-- Prove2me | solution 1 for Mata2024.Bridges.rawPolicyLegSettlement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:25.528244+00:00
-- url     : https://prove2.me/submissions/9f2de463-dfca-4f4d-a3cc-b94665355d4d

import Theorems.hex_38.hex_88.Thm_Mata2024_Bridges_rawPathEvaluation
import Theorems.hex_d6.hex_e0.Thm_Mata2024_Bridges_rawObservedLeftLimitBefore
import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (x : ℝ) (L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ)
    (hmL : Measurable L) (hmR : Measurable R) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable B ∧
      ∀ (T : ℝ≥0) (Y : ℝ≥0→ℝ), 0 < T →
        (∀ t, ContinuousWithinAt Y (Ici t) t) →
        ∀ (l r : ℝ≥0→ℝ), Monotone l → Monotone r → 0 ≤ l 0 → 0 ≤ r 0 →
          (∀ t, ContinuousWithinAt l (Ici t) t) →
          (∀ t, ContinuousWithinAt r (Ici t) t) →
          (∀ t < T,l t = L (t,Y) ∧ r t = R (t,Y)) →
          B (T,Y) = x+Y T-leftLim (fun a : ℝ => l a.toNNReal) (T:ℝ)+
            leftLim (fun a : ℝ => r a.toNNReal) (T:ℝ) := by
  obtain ⟨W,hmW,hW⟩ := Mata2024.Bridges.rawPathEvaluation
  obtain ⟨ell,hmell,hell⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore L hmL
  obtain ⟨rho,hmrho,hrho⟩ := Mata2024.Bridges.rawObservedLeftLimitBefore R hmR
  let f (z : ℝ≥0×(ℝ≥0→ℝ)) := ((z.1:ℝ),z.2)
  have hmf : Measurable f := (measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd
  let B (z : ℝ≥0×(ℝ≥0→ℝ)) := x+W z-ell (f z)+rho (f z)
  refine ⟨B,((measurable_const.add hmW).sub (hmell.comp hmf)).add (hmrho.comp hmf),?_⟩
  intro T Y hT hY l r hl hr hl0 hr0 hlc hrc hEq
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have E (A : ℝ≥0→ℝ) (g : ℝ≥0×(ℝ≥0→ℝ)→ℝ) (ell : ℝ×(ℝ≥0→ℝ)→ℝ)
      (hell : ∀ (u : ℝ≥0→ℝ) (B : StieltjesFunction ℝ), (∀ t < 0,B t = 0) →
        ∀ t : ℝ, (∀ s : ℝ≥0,(s:ℝ)<t → B s = g (s,u)) → ell (t,u) = leftLim B t)
      (hA : Monotone A) (ha : 0 ≤ A 0) (hc : ∀ t,ContinuousWithinAt A (Ici t) t)
      (he : ∀ s < T,A s = g (s,Y)) :
      ell ((T:ℝ),Y) = leftLim (fun a : ℝ => A a.toNNReal) (T:ℝ) := by
    obtain ⟨Q,hQ0,hQ,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA ha hc
    exact (hell Y Q hQ0 (T:ℝ) (fun s hs => (hQ s).trans (he s (by exact_mod_cast hs)))).trans
      (Mata2024.Bridges.stieltjesCoordinateLeftLimit Q A hQ _ ht).symm
  dsimp only [B,f]
  rw [hW Y hY T,E l L ell hell hl hl0 hlc (fun s hs => (hEq s hs).1),
    E r R rho hrho hr hr0 hrc (fun s hs => (hEq s hs).2)]
