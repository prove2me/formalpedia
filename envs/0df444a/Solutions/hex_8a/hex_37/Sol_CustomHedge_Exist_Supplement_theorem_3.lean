-- Prove2me | solution 1 for CustomHedge.Exist.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:20:25.853368+00:00
-- url     : https://prove2.me/submissions/0abf3e29-b3fa-4079-a051-3fc2308eb2c6

import Mathlib
import Definitions.hex_2d.hex_32.Def_CustomHedge_Exist_Model
import Definitions.hex_3e.hex_29.Def_CustomHedge_Exist_Supplement_Value

open CustomHedge
open CustomHedge.Exist
open CustomHedge.Exist.Supplement

open MeasureTheory ProbabilityTheory

variable {Ω EX EY EI : Type*} [MeasurableSpace Ω] [MeasurableSpace EX]
  [MeasurableSpace EY] [MeasurableSpace EI]

/-- Theorem 3 (p. 14). Let `r_IX < 1` and `ϱ > 0`, and let `(H*₀, G*₀) ∈ ℍ_X × ℍ_I` solve the
first-order system (5). Then
(12) `𝒞𝒱_{X→X+I} = (a/(2ϱ)) Var(G*₀ - E[G*₀ | 𝓕_X])`,
(13) `(a/(2ϱ)) Var(G*₀ - E[G*₀ | 𝓕_X]) ≥ (a/(2ϱ)) (1 - r_IX²) Var(E[K₀ - E[K₀ | 𝓕_X] | 𝓕_I])`,
and equality holds in (13) when `X` and `I` are independent. -/
theorem solution (M : Market Ω EX EY EI) (hS : M.Standing)
    (hr : maximalCorrelation M.P M.FI M.FX < 1) (hrho : 0 < M.rho)
    (H₀ G₀ : Ω → ℝ) (hH : InCentered M.P M.FX H₀) (hG : InCentered M.P M.FI G₀)
    (hFO : M.FirstOrder H₀ G₀) :
    CV M = M.a / (2 * M.rho) * variance (G₀ - condExp M.FX M.P G₀) M.P ∧
      M.a / (2 * M.rho) * (1 - maximalCorrelation M.P M.FI M.FX ^ 2) *
          variance (condExp M.FI M.P (K0 M - condExp M.FX M.P (K0 M))) M.P ≤
        M.a / (2 * M.rho) * variance (G₀ - condExp M.FX M.P G₀) M.P ∧
      (IndepFun M.X M.I M.P →
        M.a / (2 * M.rho) * variance (G₀ - condExp M.FX M.P G₀) M.P =
          M.a / (2 * M.rho) * (1 - maximalCorrelation M.P M.FI M.FX ^ 2) *
            variance (condExp M.FI M.P (K0 M - condExp M.FX M.P (K0 M))) M.P) := by
              obtain ⟨hP, hXm, hYm, hIm, hrev, hpos, hDm, hDpos, hD1, hD2, hrho0, ha⟩ := hS
              have hFX : M.FX ≤ ‹MeasurableSpace Ω› := hXm.comap_le
              have hFI : M.FI ≤ ‹MeasurableSpace Ω› := hIm.comap_le
              have orthX : ∀ (A Z : Ω → ℝ),
                  StronglyMeasurable[M.FX] A → MemLp A 2 M.P → MemLp Z 2 M.P →
                  condExp M.FX M.P Z =ᵐ[M.P] 0 → ∫ ω, A ω * Z ω ∂M.P = 0 := by
                intro A Z hA hA2 hZ2 hc
                have hAZ : Integrable (A * Z) M.P := hA2.integrable_mul hZ2
                have h0 : (A * condExp M.FX M.P Z) =ᵐ[M.P] 0 := hc.mono fun ω h => by simp [Pi.mul_apply, h]
                calc ∫ ω, A ω * Z ω ∂M.P = ∫ ω, (condExp M.FX M.P (A * Z)) ω ∂M.P :=
                      (integral_condExp hFX).symm
                  _ = ∫ ω, (A * condExp M.FX M.P Z) ω ∂M.P :=
                      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hA hAZ
                        (hZ2.integrable one_le_two))
                  _ = 0 := by rw [integral_congr_ae h0]; simp
              have orthI : ∀ (A Z : Ω → ℝ),
                  StronglyMeasurable[M.FI] A → MemLp A 2 M.P → MemLp Z 2 M.P →
                  condExp M.FI M.P Z =ᵐ[M.P] 0 → ∫ ω, A ω * Z ω ∂M.P = 0 := by
                intro A Z hA hA2 hZ2 hc
                have hAZ : Integrable (A * Z) M.P := hA2.integrable_mul hZ2
                have h0 : (A * condExp M.FI M.P Z) =ᵐ[M.P] 0 := hc.mono fun ω h => by simp [Pi.mul_apply, h]
                calc ∫ ω, A ω * Z ω ∂M.P = ∫ ω, (condExp M.FI M.P (A * Z)) ω ∂M.P :=
                      (integral_condExp hFI).symm
                  _ = ∫ ω, (A * condExp M.FI M.P Z) ω ∂M.P :=
                      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hA hAZ
                        (hZ2.integrable one_le_two))
                  _ = 0 := by rw [integral_congr_ae h0]; simp
              have pyth : ∀ A B : Ω → ℝ, MemLp A 2 M.P → MemLp B 2 M.P → ∫ ω, A ω * B ω ∂M.P = 0 →
                  ∫ ω, (A ω + B ω) ^ 2 ∂M.P = ∫ ω, A ω ^ 2 ∂M.P + ∫ ω, B ω ^ 2 ∂M.P := by
                intro A B hA hB h
                have e : ∀ ω, (A ω + B ω) ^ 2 = A ω ^ 2 + B ω ^ 2 + 2 * (A ω * B ω) := fun ω => by ring
                simp_rw [e]
                have i1 : ∫ ω, (A ω ^ 2 + B ω ^ 2 + 2 * (A ω * B ω)) ∂M.P
                    = ∫ ω, (A ω ^ 2 + B ω ^ 2) ∂M.P + ∫ ω, 2 * (A ω * B ω) ∂M.P :=
                  integral_add (hA.integrable_sq.add hB.integrable_sq) ((hA.integrable_mul hB).const_mul 2)
                have i2 : ∫ ω, (A ω ^ 2 + B ω ^ 2) ∂M.P = ∫ ω, A ω ^ 2 ∂M.P + ∫ ω, B ω ^ 2 ∂M.P :=
                  integral_add hA.integrable_sq hB.integrable_sq
                have i3 : ∫ ω, 2 * (A ω * B ω) ∂M.P = 2 * ∫ ω, A ω * B ω ∂M.P := integral_const_mul _ _
                rw [i1, i2, i3, h]; ring
              have czX : ∀ (Z : Ω → ℝ),
                  Integrable Z M.P → condExp M.FX M.P (Z - condExp M.FX M.P Z) =ᵐ[M.P] 0 := by
                intro Z hZ
                have hcc : condExp M.FX M.P (condExp M.FX M.P Z) = condExp M.FX M.P Z :=
                  condExp_of_stronglyMeasurable hFX stronglyMeasurable_condExp integrable_condExp
                filter_upwards [condExp_sub hZ (integrable_condExp (m := M.FX) (μ := M.P) (f := Z)) M.FX]
                  with ω h
                rw [h, Pi.sub_apply, hcc]; simp
              have czI : ∀ (Z : Ω → ℝ),
                  Integrable Z M.P → condExp M.FI M.P (Z - condExp M.FI M.P Z) =ᵐ[M.P] 0 := by
                intro Z hZ
                have hcc : condExp M.FI M.P (condExp M.FI M.P Z) = condExp M.FI M.P Z :=
                  condExp_of_stronglyMeasurable hFI stronglyMeasurable_condExp integrable_condExp
                filter_upwards [condExp_sub hZ (integrable_condExp (m := M.FI) (μ := M.P) (f := Z)) M.FI]
                  with ω h
                rw [h, Pi.sub_apply, hcc]; simp
              set π0 : Ω → ℝ := fun ω => M.pos ω - ∫ ω', M.pos ω' ∂M.P with hπ0def
              set d : Ω → ℝ := fun ω => M.rho / M.a * (1 - M.D ω) with hddef
              have hposI : Integrable M.pos M.P := hpos.integrable one_le_two
              have hDI : Integrable M.D M.P := hD2.integrable one_le_two
              have hπ02 : MemLp π0 2 M.P := hpos.sub (memLp_const _)
              have hd2 : MemLp d 2 M.P := ((memLp_const 1).sub hD2).const_mul _
              have hK0 : K0 M = π0 - d := by
                have hKi : ∫ ω', M.K ω' ∂M.P = ∫ ω', M.pos ω' ∂M.P + M.rho / M.a := by
                  have := integral_add hposI (hDI.const_mul (M.rho / M.a))
                  simp only [Market.K]; rw [this, integral_const_mul, hD1]; ring
                funext ω
                simp only [K0, Pi.sub_apply, hπ0def, hddef, hKi]; simp only [Market.K]; ring
              have hK02 : MemLp (K0 M) 2 M.P := by rw [hK0]; exact hπ02.sub hd2
              have hH2 := hH.1.2
              have hG2 := hG.1.2
              have hKX : condExp M.FX M.P (K0 M) =ᵐ[M.P] -H₀ - condExp M.FX M.P G₀ := by
                rw [hK0]
                filter_upwards [condExp_sub (hπ02.integrable one_le_two) (hd2.integrable one_le_two) M.FX,
                  hFO.1] with ω h1 h2
                simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 h2 ⊢; rw [h1, h2]; ring
              have hKI : condExp M.FI M.P (K0 M) =ᵐ[M.P] -G₀ - condExp M.FI M.P H₀ := by
                rw [hK0]
                filter_upwards [condExp_sub (hπ02.integrable one_le_two) (hd2.integrable one_le_two) M.FI,
                  hFO.2] with ω h1 h2
                simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 h2 ⊢; rw [h1, h2]; ring
              have hHX : condExp M.FX M.P H₀ = H₀ :=
                condExp_of_stronglyMeasurable hFX hH.1.1 (hH2.integrable one_le_two)
              have hGI : condExp M.FI M.P G₀ = G₀ :=
                condExp_of_stronglyMeasurable hFI hG.1.1 (hG2.integrable one_le_two)
              have hR2 : MemLp (K0 M + H₀ + G₀) 2 M.P := (hK02.add hH2).add hG2
              have hRX : condExp M.FX M.P (K0 M + H₀ + G₀) =ᵐ[M.P] 0 := by
                filter_upwards [condExp_add ((hK02.integrable one_le_two).add (hH2.integrable one_le_two))
                  (hG2.integrable one_le_two) M.FX,
                  condExp_add (hK02.integrable one_le_two) (hH2.integrable one_le_two) M.FX, hKX]
                  with ω h1 h2 h3
                rw [h1]; simp only [Pi.add_apply] at h2 ⊢; rw [h2, h3, hHX]
                simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
              have hRI : condExp M.FI M.P (K0 M + H₀ + G₀) =ᵐ[M.P] 0 := by
                filter_upwards [condExp_add ((hK02.integrable one_le_two).add (hH2.integrable one_le_two))
                  (hG2.integrable one_le_two) M.FI,
                  condExp_add (hK02.integrable one_le_two) (hH2.integrable one_le_two) M.FI, hKI]
                  with ω h1 h2 h3
                rw [h1]; simp only [Pi.add_apply] at h2 ⊢; rw [h2, h3, hGI]
                simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; ring
              have hcG2 : MemLp (condExp M.FX M.P G₀) 2 M.P := hG2.condExp one_le_two
              have hW2 : MemLp (G₀ - condExp M.FX M.P G₀) 2 M.P := hG2.sub hcG2
              have hGR : ∫ ω, G₀ ω * (K0 M + H₀ + G₀) ω ∂M.P = 0 := orthI _ _ hG.1.1 hG2 hR2 hRI
              have hcGR : ∫ ω, condExp M.FX M.P G₀ ω * (K0 M + H₀ + G₀) ω ∂M.P = 0 :=
                orthX _ _ stronglyMeasurable_condExp hcG2 hR2 hRX
              have hWR : ∫ ω, (K0 M + H₀ + G₀) ω * (-(G₀ - condExp M.FX M.P G₀)) ω ∂M.P = 0 := by
                have e : ∀ ω, (K0 M + H₀ + G₀) ω * (-(G₀ - condExp M.FX M.P G₀)) ω =
                    condExp M.FX M.P G₀ ω * (K0 M + H₀ + G₀) ω - G₀ ω * (K0 M + H₀ + G₀) ω := fun ω => by
                  simp only [Pi.neg_apply, Pi.sub_apply]; ring
                rw [integral_congr_ae (Filter.Eventually.of_forall e)]
                have i : ∫ ω, (condExp M.FX M.P G₀ ω * (K0 M + H₀ + G₀) ω - G₀ ω * (K0 M + H₀ + G₀) ω) ∂M.P
                    = ∫ ω, condExp M.FX M.P G₀ ω * (K0 M + H₀ + G₀) ω ∂M.P
                      - ∫ ω, G₀ ω * (K0 M + H₀ + G₀) ω ∂M.P :=
                  integral_sub (hcG2.integrable_mul hR2) (hG2.integrable_mul hR2)
                rw [i, hGR, hcGR]; simp
              have hL : (K0 M - condExp M.FX M.P (K0 M)) =ᵐ[M.P]
                  (K0 M + H₀ + G₀) + -(G₀ - condExp M.FX M.P G₀) := by
                filter_upwards [hKX] with ω h
                simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h ⊢; rw [h]; ring
              have hLsq : ∫ ω, (K0 M - condExp M.FX M.P (K0 M)) ω ^ 2 ∂M.P =
                  ∫ ω, (K0 M + H₀ + G₀) ω ^ 2 ∂M.P + ∫ ω, (G₀ - condExp M.FX M.P G₀) ω ^ 2 ∂M.P := by
                calc ∫ ω, (K0 M - condExp M.FX M.P (K0 M)) ω ^ 2 ∂M.P
                    = ∫ ω, ((K0 M + H₀ + G₀) ω + (-(G₀ - condExp M.FX M.P G₀)) ω) ^ 2 ∂M.P :=
                      integral_congr_ae (hL.mono fun ω h => by beta_reduce; rw [h]; rfl)
                  _ = ∫ ω, (K0 M + H₀ + G₀) ω ^ 2 ∂M.P + ∫ ω, (-(G₀ - condExp M.FX M.P G₀)) ω ^ 2 ∂M.P :=
                      pyth _ _ hR2 hW2.neg hWR
                  _ = _ := by simp only [Pi.neg_apply, neg_sq]
              have hWint : Integrable (G₀ - condExp M.FX M.P G₀) M.P := hW2.integrable one_le_two
              have hWmean : ∫ ω, (G₀ - condExp M.FX M.P G₀) ω ∂M.P = 0 := by
                simp only [Pi.sub_apply]
                rw [integral_sub (hG2.integrable one_le_two) integrable_condExp, integral_condExp hFX]
                simp
              have VarW : variance (G₀ - condExp M.FX M.P G₀) M.P =
                  ∫ ω, (G₀ - condExp M.FX M.P G₀) ω ^ 2 ∂M.P := by
                rw [variance_eq_integral hW2.aestronglyMeasurable.aemeasurable, hWmean]; simp
              have hEW2 : MemLp (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) 2 M.P := hW2.condExp one_le_two
              have hEWmean : ∫ ω, (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω ∂M.P = 0 := by
                rw [integral_condExp hFI, hWmean]
              have VarEW : variance (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) M.P =
                  ∫ ω, (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω ^ 2 ∂M.P := by
                rw [variance_eq_integral hEW2.aestronglyMeasurable.aemeasurable, hEWmean]; simp
              have hLI : condExp M.FI M.P (K0 M - condExp M.FX M.P (K0 M)) =ᵐ[M.P]
                  -condExp M.FI M.P (G₀ - condExp M.FX M.P G₀) := by
                filter_upwards [condExp_congr_ae (m := M.FI) hL,
                  condExp_add (hR2.integrable one_le_two) (hW2.neg.integrable one_le_two) M.FI,
                  condExp_neg (G₀ - condExp M.FX M.P G₀) M.FI, hRI] with ω h1 h2 h3 h4
                rw [h1, h2]; simp only [Pi.add_apply, Pi.neg_apply] at h3 h4 ⊢; rw [h3, h4]; simp
              have VarL : variance (condExp M.FI M.P (K0 M - condExp M.FX M.P (K0 M))) M.P =
                  variance (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) M.P := by
                rw [variance_congr hLI, variance_neg]
              have contr : ∫ ω, (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω ^ 2 ∂M.P ≤
                  ∫ ω, (G₀ - condExp M.FX M.P G₀) ω ^ 2 ∂M.P := by
                have hD := hW2.sub hEW2
                have e : ∫ ω, (G₀ - condExp M.FX M.P G₀) ω ^ 2 ∂M.P =
                    ∫ ω, ((condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω +
                      ((G₀ - condExp M.FX M.P G₀) - condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω) ^ 2 ∂M.P := by
                  congr 1; funext ω; simp only [Pi.sub_apply]; ring
                rw [e, pyth _ _ hEW2 hD (orthI _ _ stronglyMeasurable_condExp hEW2 hD (czI _ hWint))]
                have := integral_nonneg (μ := M.P) (f := fun ω =>
                  (((G₀ - condExp M.FX M.P G₀) - condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω) ^ 2)
                  (fun ω => sq_nonneg _)
                linarith
              have hc0 : 0 ≤ M.a / (2 * M.rho) := by positivity
              have hEWnn : 0 ≤ ∫ ω, (condExp M.FI M.P (G₀ - condExp M.FX M.P G₀)) ω ^ 2 ∂M.P :=
                integral_nonneg fun ω => sq_nonneg _
              refine ⟨?_, ?_, ?_⟩
              · have hKI' : Integrable M.K M.P := hposI.add (hDI.const_mul (M.rho / M.a))
                have hcent : ∀ V : Ω → ℝ, Integrable V M.P → ∀ k : ℝ,
                    ∫ ω, (V ω - k) ∂M.P = ∫ ω, V ω ∂M.P - k := by
                  intro V hV k
                  have := integral_sub (μ := M.P) (f := V) (g := fun _ => k) hV (integrable_const k)
                  rw [this]; simp
                have hK0mean : ∫ ω, K0 M ω ∂M.P = 0 := by
                  simp only [K0]; rw [hcent _ hKI']; ring
                have hK0I : Integrable (K0 M) M.P := hK02.integrable one_le_two
                have hval : ∀ H : Ω → ℝ, MemLp H 2 M.P → M.EQ H = 0 →
                    M.U (M.pos + H) = (M.rho * ∫ ω, M.pos ω ∂M.P +
                      M.a / 2 * (∫ ω, K0 M ω ^ 2 ∂M.P - ∫ ω, π0 ω ^ 2 ∂M.P))
                      - M.a / 2 * ∫ ω, (H ω - ∫ ω', H ω' ∂M.P + K0 M ω) ^ 2 ∂M.P := by
                  intro H hH2' hq
                  have hHI : Integrable H M.P := hH2'.integrable one_le_two
                  set m := ∫ ω', H ω' ∂M.P with hm
                  have hmean : ∫ ω, (M.pos + H) ω ∂M.P = ∫ ω, M.pos ω ∂M.P + m := integral_add hposI hHI
                  have hvar : variance (M.pos + H) M.P = ∫ ω, (π0 ω + (H ω - m)) ^ 2 ∂M.P := by
                    rw [variance_eq_integral (hpos.add hH2').aestronglyMeasurable.aemeasurable, hmean]
                    congr 1; funext ω; simp only [Pi.add_apply, hπ0def]; ring
                  have hA : MemLp (fun ω => H ω - m) 2 M.P := hH2'.sub (memLp_const m)
                  have hK0' : ∀ ω, K0 M ω = π0 ω - d ω := fun ω => by rw [hK0]; rfl
                  have hB : MemLp (fun ω => π0 ω + (H ω - m)) 2 M.P := hπ02.add hA
                  have e0 : ∫ ω, (H ω - m + K0 M ω) ^ 2 ∂M.P =
                      ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2 - π0 ω ^ 2 - 2 * ((H ω - m) * d ω)) ∂M.P := by
                    congr 1; funext ω; rw [hK0']; ring
                  have i1 : ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2 - π0 ω ^ 2 - 2 * ((H ω - m) * d ω)) ∂M.P
                      = ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2 - π0 ω ^ 2) ∂M.P
                        - ∫ ω, 2 * ((H ω - m) * d ω) ∂M.P :=
                    integral_sub ((hB.integrable_sq.add hK02.integrable_sq).sub hπ02.integrable_sq)
                      ((hA.integrable_mul hd2).const_mul 2)
                  have i2 : ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2 - π0 ω ^ 2) ∂M.P
                      = ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2) ∂M.P - ∫ ω, π0 ω ^ 2 ∂M.P :=
                    integral_sub (hB.integrable_sq.add hK02.integrable_sq) hπ02.integrable_sq
                  have i3 : ∫ ω, ((π0 ω + (H ω - m)) ^ 2 + K0 M ω ^ 2) ∂M.P
                      = ∫ ω, (π0 ω + (H ω - m)) ^ 2 ∂M.P + ∫ ω, K0 M ω ^ 2 ∂M.P :=
                    integral_add hB.integrable_sq hK02.integrable_sq
                  have i4 : ∫ ω, 2 * ((H ω - m) * d ω) ∂M.P = 2 * ∫ ω, (H ω - m) * d ω ∂M.P :=
                    integral_const_mul _ _
                  set c := M.rho / M.a with hc
                  have f0 : ∫ ω, (H ω - m) * d ω ∂M.P =
                      ∫ ω, (c * H ω - c * m - c * (H ω * M.D ω) + c * m * M.D ω) ∂M.P := by
                    congr 1; funext ω; simp only [hddef]; ring
                  have j1 : ∫ ω, (c * H ω - c * m - c * (H ω * M.D ω) + c * m * M.D ω) ∂M.P
                      = ∫ ω, (c * H ω - c * m - c * (H ω * M.D ω)) ∂M.P + ∫ ω, c * m * M.D ω ∂M.P :=
                    integral_add (((hHI.const_mul c).sub (integrable_const _)).sub
                      ((hH2'.integrable_mul hD2).const_mul c)) (hDI.const_mul (c * m))
                  have j2 : ∫ ω, (c * H ω - c * m - c * (H ω * M.D ω)) ∂M.P
                      = ∫ ω, (c * H ω - c * m) ∂M.P - ∫ ω, c * (H ω * M.D ω) ∂M.P :=
                    integral_sub ((hHI.const_mul c).sub (integrable_const _))
                      ((hH2'.integrable_mul hD2).const_mul c)
                  have j3 : ∫ ω, (c * H ω - c * m) ∂M.P = ∫ ω, c * H ω ∂M.P - ∫ ω, c * m ∂M.P :=
                    integral_sub (hHI.const_mul c) (integrable_const _)
                  have j4 : ∫ ω, c * H ω ∂M.P = c * m := integral_const_mul _ _
                  have j5 : ∫ ω, c * m ∂M.P = c * m := by simp
                  have j6 : ∫ ω, c * (H ω * M.D ω) ∂M.P = c * M.EQ H := integral_const_mul _ _
                  have j7 : ∫ ω, c * m * M.D ω ∂M.P = c * m := by rw [integral_const_mul, hD1]; ring
                  simp only [Market.U]
                  rw [hmean, hvar, e0, i1, i2, i3, i4, f0, j1, j2, j3, j4, j5, j6, j7, hq, hc]
                  field_simp; ring
                have hshift : ∀ V : Ω → ℝ, MemLp V 2 M.P → M.EQ (fun ω => V ω - M.EQ V) = 0 := by
                  intro V hV
                  have e : ∀ ω, (V ω - M.EQ V) * M.D ω = V ω * M.D ω - M.EQ V * M.D ω := fun ω => by ring
                  have i := integral_sub (μ := M.P) (f := fun ω => V ω * M.D ω)
                    (g := fun ω => M.EQ V * M.D ω) (hV.integrable_mul hD2) (hDI.const_mul _)
                  show ∫ ω, (V ω - M.EQ V) * M.D ω ∂M.P = 0
                  simp_rw [e]; rw [i, integral_const_mul, hD1]; simp only [Market.EQ]; ring
                have ha2 : 0 ≤ M.a / 2 := by positivity
                -- X optimum
                have hV2 : MemLp (fun ω => -condExp M.FX M.P (K0 M) ω) 2 M.P := (hK02.condExp one_le_two).neg
                have hVmean : ∫ ω, -condExp M.FX M.P (K0 M) ω ∂M.P = 0 := by
                  rw [integral_neg, integral_condExp hFX, hK0mean]; simp
                have hUX : Ustar M (claimsX M) = (M.rho * ∫ ω, M.pos ω ∂M.P +
                      M.a / 2 * (∫ ω, K0 M ω ^ 2 ∂M.P - ∫ ω, π0 ω ^ 2 ∂M.P))
                      - M.a / 2 * ∫ ω, (K0 M - condExp M.FX M.P (K0 M)) ω ^ 2 ∂M.P := by
                  unfold Ustar
                  apply IsGreatest.csSup_eq
                  constructor
                  · refine ⟨fun ω => -condExp M.FX M.P (K0 M) ω - M.EQ (fun ω => -condExp M.FX M.P (K0 M) ω),
                      ⟨⟨stronglyMeasurable_condExp.neg.sub stronglyMeasurable_const,
                        hV2.sub (memLp_const _)⟩, hshift _ hV2⟩, ?_⟩
                    show M.U (M.pos + _) = _
                    rw [hval (fun ω => -condExp M.FX M.P (K0 M) ω - M.EQ (fun ω => -condExp M.FX M.P (K0 M) ω))
                      (hV2.sub (memLp_const _)) (hshift _ hV2),
                      hcent _ (hV2.integrable one_le_two), hVmean]
                    congr 3; funext ω; simp only [Pi.sub_apply]; ring
                  · rintro y ⟨H, ⟨hHc, hq⟩, rfl⟩
                    show M.U (M.pos + H) ≤ _
                    rw [hval H hHc.2 hq]
                    have hA2 : MemLp (fun ω => H ω - ∫ ω', H ω' ∂M.P + condExp M.FX M.P (K0 M) ω) 2 M.P :=
                      (hHc.2.sub (memLp_const _)).add (hK02.condExp one_le_two)
                    have hAs : StronglyMeasurable[M.FX]
                        (fun ω => H ω - ∫ ω', H ω' ∂M.P + condExp M.FX M.P (K0 M) ω) :=
                      (hHc.1.sub stronglyMeasurable_const).add stronglyMeasurable_condExp
                    have hL2 : MemLp (K0 M - condExp M.FX M.P (K0 M)) 2 M.P :=
                      hK02.sub (hK02.condExp one_le_two)
                    have e : ∫ ω, (H ω - ∫ ω', H ω' ∂M.P + K0 M ω) ^ 2 ∂M.P =
                        ∫ ω, ((H ω - ∫ ω', H ω' ∂M.P + condExp M.FX M.P (K0 M) ω) +
                          (K0 M - condExp M.FX M.P (K0 M)) ω) ^ 2 ∂M.P := by
                      congr 1; funext ω; simp only [Pi.sub_apply]; ring
                    rw [e, pyth _ _ hA2 hL2 (orthX _ _ hAs hA2 hL2 (czX _ hK0I))]
                    have := mul_nonneg ha2 (integral_nonneg (μ := M.P)
                      (f := fun ω => (H ω - ∫ ω', H ω' ∂M.P + condExp M.FX M.P (K0 M) ω) ^ 2)
                      (fun ω => sq_nonneg _))
                    nlinarith
                -- XI optimum
                have hS2 : MemLp (fun ω => H₀ ω + G₀ ω) 2 M.P := hH2.add hG2
                have hSmean : ∫ ω, (H₀ ω + G₀ ω) ∂M.P = 0 := by
                  rw [integral_add (hH2.integrable one_le_two) (hG2.integrable one_le_two), hH.2, hG.2]
                  simp
                have hUXI : Ustar M (claimsXI M) = (M.rho * ∫ ω, M.pos ω ∂M.P +
                      M.a / 2 * (∫ ω, K0 M ω ^ 2 ∂M.P - ∫ ω, π0 ω ^ 2 ∂M.P))
                      - M.a / 2 * ∫ ω, (K0 M + H₀ + G₀) ω ^ 2 ∂M.P := by
                  unfold Ustar
                  apply IsGreatest.csSup_eq
                  constructor
                  · refine ⟨fun ω => (H₀ ω + G₀ ω) - M.EQ (fun ω => H₀ ω + G₀ ω),
                      ⟨⟨fun ω => H₀ ω - M.EQ (fun ω => H₀ ω + G₀ ω), G₀,
                        ⟨hH.1.1.sub stronglyMeasurable_const, hH2.sub (memLp_const _)⟩, hG.1,
                        by funext ω; simp only [Pi.add_apply]; ring⟩, hshift _ hS2⟩, ?_⟩
                    show M.U (M.pos + _) = _
                    rw [hval (fun ω => (H₀ ω + G₀ ω) - M.EQ (fun ω => H₀ ω + G₀ ω))
                      (hS2.sub (memLp_const _)) (hshift _ hS2),
                      hcent _ (hS2.integrable one_le_two), hSmean]
                    congr 3; funext ω; simp only [Pi.add_apply]; ring
                  · rintro y ⟨Z, ⟨⟨H, G, hHc, hGc, rfl⟩, hq⟩, rfl⟩
                    show M.U (M.pos + (H + G)) ≤ _
                    rw [hval _ (hHc.2.add hGc.2) hq]
                    set k := ∫ ω', (H + G) ω' ∂M.P
                    have hA1 : MemLp (fun ω => H ω - k - H₀ ω) 2 M.P :=
                      (hHc.2.sub (memLp_const _)).sub hH2
                    have hA1s : StronglyMeasurable[M.FX] (fun ω => H ω - k - H₀ ω) :=
                      (hHc.1.sub stronglyMeasurable_const).sub hH.1.1
                    have hA2 : MemLp (fun ω => G ω - G₀ ω) 2 M.P := hGc.2.sub hG2
                    have hA2s : StronglyMeasurable[M.FI] (fun ω => G ω - G₀ ω) := hGc.1.sub hG.1.1
                    have o1 := orthX _ _ hA1s hA1 hR2 hRX
                    have o2 := orthI _ _ hA2s hA2 hR2 hRI
                    have hA : MemLp (fun ω => (H ω - k - H₀ ω) + (G ω - G₀ ω)) 2 M.P := hA1.add hA2
                    have o : ∫ ω, ((H ω - k - H₀ ω) + (G ω - G₀ ω)) * (K0 M + H₀ + G₀) ω ∂M.P = 0 := by
                      have i := integral_add (μ := M.P)
                        (f := fun ω => (H ω - k - H₀ ω) * (K0 M + H₀ + G₀) ω)
                        (g := fun ω => (G ω - G₀ ω) * (K0 M + H₀ + G₀) ω)
                        (hA1.integrable_mul hR2) (hA2.integrable_mul hR2)
                      simp_rw [add_mul]; rw [i, o1, o2]; simp
                    have e : ∫ ω, ((H + G) ω - k + K0 M ω) ^ 2 ∂M.P =
                        ∫ ω, (((H ω - k - H₀ ω) + (G ω - G₀ ω)) + (K0 M + H₀ + G₀) ω) ^ 2 ∂M.P := by
                      congr 1; funext ω; simp only [Pi.add_apply]; ring
                    rw [e, pyth _ _ hA hR2 o]
                    have := mul_nonneg ha2 (integral_nonneg (μ := M.P)
                      (f := fun ω => ((H ω - k - H₀ ω) + (G ω - G₀ ω)) ^ 2)
                      (fun ω => sq_nonneg _))
                    nlinarith
                unfold CV flexValue
                rw [hUX, hUXI, hLsq, VarW]
                field_simp
                ring
              · rw [VarL, VarEW, VarW]
                have hr2 := sq_nonneg (maximalCorrelation M.P M.FI M.FX)
                nlinarith [mul_nonneg (mul_nonneg hc0 hr2) hEWnn, mul_le_mul_of_nonneg_left contr hc0]
              · intro hind
                have hindFI : Indep M.FI M.FX M.P := ((IndepFun_iff_Indep _ _ _).1 hind).symm
                have hcG0 : condExp M.FX M.P G₀ =ᵐ[M.P] 0 := by
                  filter_upwards [condExp_indep_eq hFI hFX hG.1.1 hindFI] with ω h
                  rw [h, hG.2]; rfl
                have hr0 : maximalCorrelation M.P M.FI M.FX = 0 := by
                  have hS0 : ∀ r ∈ {r : ℝ | ∃ φ ψ : Ω → ℝ, InCentered M.P M.FI φ ∧ InCentered M.P M.FX ψ ∧
                      0 < variance φ M.P ∧ 0 < variance ψ M.P ∧ r = pearsonCorr M.P φ ψ}, r = 0 := by
                    rintro r ⟨φ, ψ, hφ, hψ, -, -, rfl⟩
                    unfold pearsonCorr
                    rw [hφ.2, hψ.2]; simp only [sub_zero]
                    have hφψ : IndepFun φ ψ M.P := (IndepFun_iff_Indep _ _ _).2
                      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hindFI
                        hφ.1.1.measurable.comap_le) hψ.1.1.measurable.comap_le)
                    have := hφψ.integral_mul_eq_mul_integral hφ.1.2.aestronglyMeasurable
                      hψ.1.2.aestronglyMeasurable
                    simp only [Pi.mul_apply] at this
                    rw [this, hφ.2]; simp
                  unfold maximalCorrelation
                  exact le_antisymm (Real.sSup_nonpos fun r hr => (hS0 r hr).le)
                    (Real.sSup_nonneg fun r hr => (hS0 r hr).ge)
                have hWG : (G₀ - condExp M.FX M.P G₀) =ᵐ[M.P] G₀ := by
                  filter_upwards [hcG0] with ω h
                  simp [h]
                have hEWG : condExp M.FI M.P (G₀ - condExp M.FX M.P G₀) =ᵐ[M.P] G₀ := by
                  have := condExp_congr_ae (m := M.FI) hWG
                  rw [hGI] at this; exact this
                rw [VarL, variance_congr hEWG, variance_congr hWG, hr0]; ring
