-- Prove2me | solution 1 for GlobalTheory.Mem.TupHecke.eq_self_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:11:44.823414+00:00
-- url     : https://prove2.me/submissions/dd4d491d-e5a7-4b9e-b04b-ece89b5192cb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8e.hex_ac.Thm_GlobalTheory_AdLat_integral_finiteAdele_complete_separated
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupHecke
variable {L : Type} [Field L] [NumberField L]
variable {G : Type} [CommGroup G]
namespace GlobalTheory.Mem.TupHecke
theorem _root_.solution (φ : FiniteAdeleRing (𝓞 L) L →+* FiniteAdeleRing (𝓞 L) L)
    (h1 : ∀ x : L, φ (algebraMap L _ x) = algebraMap L _ x)
    (h2 : ∀ z : FiniteAdeleRing (𝓞 L) L, (∀ P, Valued.v (z P) ≤ 1) → ∀ P, Valued.v (φ z P) ≤ 1)
    (z : FiniteAdeleRing (𝓞 L) L) : φ z = z := by
  rw [← sub_eq_zero]
  refine (GlobalTheory.AdLat.integral_finiteAdele_complete_separated L).1 _ fun N hN => ?_
  obtain ⟨x, a, ha, rfl⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat L N hN).1 z
  refine ⟨φ a - a, fun v => sub_mem (h2 a ha v) (ha v), ?_⟩
  rw [map_add, h1, map_nsmul, smul_sub]
  abel
end GlobalTheory.Mem.TupHecke
