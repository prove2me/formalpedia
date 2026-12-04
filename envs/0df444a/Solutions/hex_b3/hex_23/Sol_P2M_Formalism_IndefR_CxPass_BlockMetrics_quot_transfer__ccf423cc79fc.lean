-- Prove2me | solution 1 for P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:24:15.230378+00:00
-- url     : https://prove2.me/submissions/731b5d66-b589-4f47-97eb-ad842f62c1af

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_eb.hex_0f.Thm_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer
import Theorems.hex_59.hex_c3.Thm_Formalism_IndefR_CxPass_BlockMetrics_quotThrough_holds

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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K)
    (hJ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, P, ψ⟩ Z) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, P, ψ⟩ Z) v x y =
      (((Nat.card P : ℝ)⁻¹ : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (J *ᵥ x) (J *ᵥ y) := by
  exact quot_transfer quotThrough_holds B hv0 h X hX P ψ Z hZ J hJ v x y
end Formalism.IndefR.CxPass.BlockMetrics
