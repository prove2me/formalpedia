-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckean93EsscherNormalisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:52:29.955492+00:00
-- url     : https://prove2.me/submissions/2adc8ec3-7387-4b74-adba-1d97efdeda49

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_6e.hex_7c.Thm_Kyprianou_Ch09_McKean_largestRootRightContinuity
import Theorems.hex_f2.hex_de.Thm_Kyprianou_Ch09_McKean_esscherRootCriticalSlope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Topology
set_option autoImplicit false

/-- Convert the actual WH moment into the exact coefficient cancellation
for McKean's two scale terms, including the zero and critical rates. -/
theorem solution (ψ : ℝ → ℝ) (m q : ℝ) (hq : 0 ≤ q)
    (h₀ : ψ 0 = 0) (hConv : ConvexOn ℝ (Ici 0) ψ)
    (hDiff : DifferentiableAt ℝ ψ 1)
    (hRoot : ∀ r : ℝ, 0 ≤ r → PhiIsLargestRoot ψ r)
    (hCut : ∀ r b : ℝ, 0 < r → 0 ≤ b → (Phi ψ r < b ↔ r < ψ b))
    (hPos0 : q = 0 → ∀ b : ℝ, 0 < b → 0 < ψ b)
    (hWH : 0 < q → Phi ψ q*(q-ψ 1)*m = q*(Phi ψ q-1))
    (hCrit : 0 < q → q = ψ 1 → 0 < deriv ψ 1 → m = q / (Phi ψ q * deriv ψ 1))
    (hZero : q = 0 → m * ψ 1 = esscherDownCoefficient ψ 0 q) :
    let φ := Phi ψ q
    let d₀ := esscherDownCoefficient ψ 0 q
    let d₁ := esscherDownCoefficient ψ 1 q
    m*d₁=d₀ ∧ (φ ≠ 0 → q ≠ ψ 1 → m = q*(φ-1)/(φ*(q-ψ 1))) ∧
      (q = ψ 1 → 0 < q → 0 < deriv ψ 1 → m = q/deriv ψ 1) := by
  intro φ d₀ d₁
  have hφ : 0 ≤ φ := (hRoot q hq).2.1.1
  have hφq : ψ φ = q := (hRoot q hq).2.1.2
  rcases eq_or_lt_of_le hq with hq0' | hqp
  · have hq0 : q = 0 := hq0'.symm
    have hφ0 : φ = 0 := by
      by_contra h
      have hP := hPos0 hq0 φ (lt_of_le_of_ne hφ (Ne.symm h))
      rw [hφq,hq0] at hP
      exact (lt_irrefl _ hP).elim
    have hψP := hPos0 hq0 1 zero_lt_one
    have hq1 : q ≠ ψ 1 := by rw [hq0]; exact hψP.ne
    have hd₁ : d₁ = ψ 1 := by
      unfold d₁ esscherDownCoefficient
      rw [if_neg hq1]
      change (q-ψ 1)/(φ-1) = ψ 1
      rw [hq0,hφ0]
      ring
    exact ⟨hd₁.symm ▸ hZero hq0,fun h => (h hφ0).elim,fun _ h => ((hq0 ▸ h).false).elim⟩
  · have hφP : 0 < φ := by
      refine lt_of_le_of_ne hφ ?_
      intro hh
      rw [←hh,h₀] at hφq
      exact hqp.ne' hφq.symm
    have hqψ₀ : q ≠ ψ 0 := by rw [h₀]; exact hqp.ne'
    have hD₀ : d₀ = q/φ := by
      unfold d₀ esscherDownCoefficient
      rw [if_neg hqψ₀,h₀,sub_zero,sub_zero]
    by_cases hc : q = ψ 1
    · have hφ₁ : φ = 1 := by
        have h := hWH hqp
        rw [hc,sub_self,mul_zero,zero_mul,← hc] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hqp.ne')
      have hφ₁' : Phi ψ q = 1 := hφ₁
      have hSlope := hConv.slope_le_deriv (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
        (show (1 : ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one) zero_lt_one hDiff
      rw [slope_def_field,h₀,sub_zero,sub_zero,div_one,← hc] at hSlope
      have hDer : 0 < deriv ψ 1 := hqp.trans_le hSlope
      have hAround (b : ℝ) (hb : 1 < b) : ψ 1 < ψ b := by
        rw [← hc]
        exact (hCut q b hqp (zero_le_one.trans hb.le)).mp (by simpa only [hφ₁'] using hb)
      obtain ⟨hCont,hR⟩ := Kyprianou.Ch09.McKean.largestRootRightContinuity
        ψ (Phi ψ) 1 zero_le_one (hc ▸ hqp.le) hAround
        (fun r hr => (hRoot r hr.le).2.1.2) hCut
      have hLim := Kyprianou.Ch09.McKean.esscherRootCriticalSlope ψ (Phi ψ) 1 (deriv ψ 1)
        hDiff.hasDerivAt hCont hR
      have hD₁ : d₁ = deriv ψ 1 := by
        unfold d₁ esscherDownCoefficient
        rw [if_pos hc]
        have hExists : ∃ L : ℝ,
            Tendsto (fun h => h / (Phi ψ (h+ψ 1)-1)) (𝓝[>] 0) (𝓝 L) := ⟨_,hLim⟩
        exact tendsto_nhds_unique (Classical.epsilon_spec hExists) hLim
      have hM₁ := hCrit hqp hc hDer
      rw [hφ₁',one_mul] at hM₁
      refine ⟨?_,fun _ hn => (hn hc).elim,fun _ _ _ => hM₁⟩
      rw [hD₀,hD₁,hφ₁,div_one,hM₁,div_mul_cancel₀ _ hDer.ne']
    · have hφ₁ : φ-1 ≠ 0 := fun h => hc (by simpa [sub_eq_zero.mp h] using hφq.symm)
      have hd₁ : d₁ = (q-ψ 1)/(φ-1) := by simp [d₁,esscherDownCoefficient,hc,φ]
      have hM : m = q*(φ-1)/(φ*(q-ψ 1)) := by
        apply (eq_div_iff (mul_ne_zero hφP.ne' (sub_ne_zero.mpr hc))).mpr
        linear_combination hWH hqp
      refine ⟨?_,fun _ _ => hM,fun h => (hc h).elim⟩
      rw [hD₀,hd₁,hM]
      field_simp
