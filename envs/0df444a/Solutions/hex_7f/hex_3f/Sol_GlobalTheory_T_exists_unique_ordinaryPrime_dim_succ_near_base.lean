-- Prove2me | solution 1 for GlobalTheory.T.exists_unique_ordinaryPrime_dim_succ_near_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:29:48.655622+00:00
-- url     : https://prove2.me/submissions/38188470-cacd-444e-b8d7-0c981cf5d864

import Mathlib
import Definitions.hex_b7.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePoint
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_9a.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePointStatement
import Theorems.hex_fe.hex_f6.Thm_GlobalTheory_OrdLoc_saturatedOrdinaryIdeal_smooth_at_residualRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E] [IsFractionRing O E] (x : U.R →ₐ[O] O), IsBase D.η D.Ψ U.r.hom x → GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker x ∧ ∃ (n : ℕ) (P : Ideal U.R) (φ : U.R →ₐ[O] MvPowerSeries (Fin n) E), UpperTheory.V.Loc.IsCompl P x φ ∧ GlobalTheory.OrdLoc.IY D U ≤ P ∧ (∃ y, x y ≠ 0 ∧ ∀ a ∈ P, y * a ∈ GlobalTheory.OrdLoc.IY D U) ∧ P = GlobalTheory.OrdLoc.It D U ∧ GlobalTheory.OrdLoc.primesAt0 D U = {P} ∧ ringKrullDim (U.R ⧸ P) = (n + 1 : ℕ) := by
  first | exact @GlobalTheory.OrdLoc.saturatedOrdinaryIdeal_smooth_at_residualRep | exact GlobalTheory.OrdLoc.saturatedOrdinaryIdeal_smooth_at_residualRep | (intros; apply GlobalTheory.OrdLoc.saturatedOrdinaryIdeal_smooth_at_residualRep <;> assumption)
end _root_.GlobalTheory.T
