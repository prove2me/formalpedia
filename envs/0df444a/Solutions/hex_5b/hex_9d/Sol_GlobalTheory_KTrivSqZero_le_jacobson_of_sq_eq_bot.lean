-- Prove2me | solution 1 for GlobalTheory.KTrivSqZero.le_jacobson_of_sq_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:51:28.930103+00:00
-- url     : https://prove2.me/submissions/ebe1859a-9a66-4af2-9eec-f37d218ce5c1

import Mathlib
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnFibre
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPolarisationTrivialLiftsSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.KTrivSqZero
theorem solution {R : Type} [CommRing R] {J : Ideal R} (h : J ^ 2 = ⊥) : J ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hxy : x * y ∈ J := J.mul_mem_right y hx
  have hn : IsNilpotent (x * y) := ⟨2, by
    have : (x * y) ^ 2 ∈ J ^ 2 := by rw [pow_two, pow_two]; exact Ideal.mul_mem_mul hxy hxy
    rw [h] at this; simpa using this⟩
  have := hn.neg.isUnit_one_sub
  simpa [add_comm] using this
