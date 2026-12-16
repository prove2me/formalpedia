-- Prove2me | solution 1 for GlobalTheory.CentCls.Fin.classes_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:04:41.726323+00:00
-- url     : https://prove2.me/submissions/d17763e0-afaa-4e52-86a4-438257f75c03

import Mathlib
import Definitions.hex_d5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TCAlt
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorus
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeCentraliserClassNumberFiniteBorel
import Theorems.hex_14.hex_0c.Thm_GlobalTheory_CentCls_Fin_classes_finite_of_locus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_41.Thm_GlobalTheory_TorLoc_exists_locus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.CentCls GlobalTheory.CentCls.Fin
namespace GlobalTheory.CentCls.Fin
theorem _root_.solution :
    ∀ (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D) (p : ℕ) [Fact p.Prime], letI : TopologicalSpace (AfP p ⊗[ℚ] D) := moduleTopology (AfP p) (AfP p ⊗[ℚ] D); letI : TopologicalSpace (ℚ_[p] ⊗[ℚ] D) := moduleTopology ℚ_[p] (ℚ_[p] ⊗[ℚ] D); ∀ U : Subgroup (((AfP p ⊗[ℚ] D)ˣ × (AfP p)ˣ) × ((ℚ_[p] ⊗[ℚ] D)ˣ × ℚ_[p]ˣ)), (∃ O : Set (((AfP p ⊗[ℚ] D)ˣ × (AfP p)ˣ) × ((ℚ_[p] ⊗[ℚ] D)ˣ × ℚ_[p]ˣ)), IsOpen O ∧ 1 ∈ O ∧ ∀ z ∈ O, GlobalTheory.CentCls.TC D σ β y (AfP p) z.1 → GlobalTheory.CentCls.TC D σ β y ℚ_[p] z.2 → z ∈ U) → ∃ S : Finset (((AfP p ⊗[ℚ] D)ˣ × (AfP p)ˣ) × ((ℚ_[p] ⊗[ℚ] D)ˣ × ℚ_[p]ˣ)), ∀ z : ((AfP p ⊗[ℚ] D)ˣ × (AfP p)ˣ) × ((ℚ_[p] ⊗[ℚ] D)ˣ × ℚ_[p]ˣ), GlobalTheory.CentCls.TC D σ β y (AfP p) z.1 → GlobalTheory.CentCls.TC D σ β y ℚ_[p] z.2 → ∃ γ : Dˣ × ℚˣ, (γ.1 : D) * β * (σ (γ.1 : D)).unop = algebraMap ℚ D (γ.2 : ℚ) * β ∧ Commute (γ.1 : D) y ∧ ∃ s ∈ S, ∃ u ∈ U, z = GlobalTheory.TorCls.dg D p γ * s * u :=
  classes_finite_of_locus GlobalTheory.TorLoc.exists_locus
end GlobalTheory.CentCls.Fin
