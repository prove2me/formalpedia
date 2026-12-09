-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveActualLevyDecompositionWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T22:06:25.778876+00:00
-- url     : https://prove2.me/submissions/4667a791-1eb3-41c7-b8ce-3432f6d8e5f6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_fe.hex_88.Thm_Noba2021_Bridges_finitePositiveActualPoissonJumpProcess
import Theorems.hex_02.hex_92.Thm_Noba2021_Bridges_finitePositiveJumpCoreCoordinateLawWithChapterEight
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hfin : M.ν (Ioi 0)<⊤) (hpos : 0<M.ν (Ioi 0)) :
    let lam := M.ν.restrict (Ioi 0)
    ∃ (Λ Ξ : Type) (mΛ : MeasurableSpace Λ) (mΞ : MeasurableSpace Ξ),
      letI : MeasurableSpace Λ := mΛ
      letI : MeasurableSpace Ξ := mΞ
      ∃ (Q : Measure Λ) (R : Measure Ξ) (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
        (S : LevyKhintchineTriple),
        IsProbabilityMeasure Q ∧ IsProbabilityMeasure R ∧
        IsLevyProcess Y Q ∧ IsLevyProcess J R ∧ (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (J t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) ∧
        let τ (ω : Ξ) := firstAbove J 0 ω
        let T (ω : Ξ) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
        let L (ω : Ξ) := J ((τ ω).untopD 0) ω
        (∀ᵐ ω ∂ R, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω ∧
          ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) ∧
        AEMeasurable T R ∧ AEMeasurable L R ∧
        R.map (fun ω => (T ω,L ω)) = (expMeasure (lam univ).toReal).prod ((lam univ)⁻¹ • lam) := by
  dsimp only
  obtain ⟨Ξ,mΞ,R,J,hR,hJ,hJm,hJc,hJFirst⟩ :=
    Noba2021.Bridges.finitePositiveActualPoissonJumpProcess M.ν hfin hpos
  letI : MeasurableSpace Ξ := mΞ
  letI : IsProbabilityMeasure R := hR
  obtain ⟨Λ,mΛ,Q,Y,S,hQ,hY,hYm,hSν,hSσ,hSdr,hYc,hLaw⟩ :=
    Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawWithChapterEight M R hfin J hJ hJm hJc
  exact ⟨Λ,Ξ,mΛ,mΞ,Q,R,Y,J,S,hQ,hR,hY,hJ,hYm,hJm,hSν,hSσ,hSdr,hYc,hLaw,hJFirst⟩
