-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.rowXE_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:02.481246+00:00
-- url     : https://prove2.me/submissions/a7a2c07d-bf1f-4120-b073-2b3b7bef8cd0

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_2d.hex_53.Thm_Formalism_IndefR_CxPass_In_partPr_map
import Theorems.hex_68.hex_69.Thm_Formalism_L2_DIV_rowXE_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution {Bs : DefBase K} (D1 D2 : DefSide Bs) (h1 : D1.WF) (h2 : D2.WF)
    (Y1 : Matrix (Fin (D1.dQ Bs.μ0)) (Fin (D1.dQ Bs.μ0)) ℂ) (hY1 : IsUnit Y1.det)
    (Y2 : Matrix (Fin (D2.dQ Bs.μ0)) (Fin (D2.dQ Bs.μ0)) ℂ) (hY2 : IsUnit Y2.det)
    (κ : InfinitePlace K → ℝ) (hκ : ∀ v, 0 < κ v) (lam : Bs.J → Bs.Ix → InfinitePlace K → ℝ)
    (hlam : ∀ j p v, 0 < lam j p v) (M : Matrix (Fin (D2.dQ Bs.μ0)) (Fin (D1.dQ Bs.μ0)) K)
    (hM : ∀ p x, x ∈ D1.Qp Bs.μ0 p → M *ᵥ x ∈ D2.Qp Bs.μ0 p) (c : ℂ) (v : InfinitePlace K) (hv : v ≠ Bs.v0)
    (hq : ∀ x y, Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (D1.XQ Bs.μ0) v x y =
      c * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (D2.XQ Bs.μ0) v (M *ᵥ x) (M *ᵥ y))
    (x y : Fin (D1.dQ Bs.μ0) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (rowXE D1 Y1 κ lam) v x y =
      c * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (rowXE D2 Y2 κ lam) v (M *ᵥ x) (M *ᵥ y) := by
  rw [(rowXE_spec (Df := D1) h1 Y1 hY1 κ hκ lam hlam).2.2 v hv x y,
    (rowXE_spec (Df := D2) h2 Y2 hY2 κ hκ lam hlam).2.2 v hv (M *ᵥ x) (M *ᵥ y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [partPr_map D1 D2 h1 h2 M hM p x, partPr_map D1 D2 h1 h2 M hM p y, hq]
  ring
end Formalism.IndefR.CxPass.In
