-- Prove2me | solution 1 for BookProof.NavierStokesFlow.FockLagrangian.nsFullData_hasZeroDeficiencyOn_of_continuumFock
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-18T21:38:44.754594+00:00
-- url     : https://prove2.me/submissions/7d291c70-6f8a-4c1d-bdc9-48a632af12e2

-- Generated from ChapterNavierStokesFockParcels.lean — solution of BookProof.NavierStokesFlow.FockLagrangian.nsFullData_hasZeroDeficiencyOn_of_continuumFock
import Mathlib
import Definitions.hex_b5.hex_ba.Def_ChapterNavierStokesFockParcels
import Theorems.hex_a0.hex_cc.Thm_BookProof_NavierStokesFlow_LagrangianEsa_NSFullData_hasZeroDeficiencyOn_of_lagrangian
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_dd.hex_a3.Def_ChapterNavierStokesFockLagrangian
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockLagrangian



open MeasureTheory



open FullEsa FockContinuum
open BookProof.NavierStokesFlow.FullEsa.NSFullData

variable {Ω : Type*} [MeasurableSpace Ω]
variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (d : FullEsa.NSFullData F)
    (μ : Measure Ω) {p q dr : Fin 3 → Ω → ℝ} {cf : Ω → ℝ} (hp : ∀ i, Measurable (p i))
    (hq : ∀ i, Measurable (q i)) (hd : ∀ i, Measurable (dr i)) (hc : Measurable cf)
    (force : Fin 3 → ℝ) {nu : ℝ} (hnu : 0 ≤ nu)
    (W : F ≃ₗᵢ[ℂ] Lp ℂ 2 (fockMeasure μ))
    (hmap : ∀ x : d.D, W (x : F) ∈ (fockLagSymbols μ hp hq hd hc force hnu).data.D)
    (hsurj : ∀ y : (fockLagSymbols μ hp hq hd hc force hnu).data.D,
      ∃ x : d.D, W (x : F) = (y : Lp ℂ 2 (fockMeasure μ)))
    (hint : ∀ x : d.D,
      (((fockLagSymbols μ hp hq hd hc force hnu).data.hFull ⟨W (x : F), hmap x⟩ :
        (fockLagSymbols μ hp hq hd hc force hnu).data.D) : Lp ℂ 2 (fockMeasure μ))
        = W ((d.hamiltonian x : F))) :
    HasZeroDeficiencyOn d.D d.hamiltonian :=
  LagrangianEsa.NSFullData.hasZeroDeficiencyOn_of_lagrangian d _ W hmap hsurj hint
      (fockLagrangian_hasZeroDeficiencyOn μ hp hq hd hc force hnu)
