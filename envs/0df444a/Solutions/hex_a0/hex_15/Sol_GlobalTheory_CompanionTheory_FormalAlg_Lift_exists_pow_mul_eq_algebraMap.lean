-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_pow_mul_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:39:04.384759+00:00
-- url     : https://prove2.me/submissions/b54d1a5d-031b-4a38-a44a-9cfcdae03c4e

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (f : A)
    [IsLocalization.Away f B] (c g : B) (hn : IsNilpotent (c - algebraMap A B f)) :
    ∃ (k : ℕ) (h : A), algebraMap A B h = c ^ k * g := by
  obtain ⟨E, hE⟩ := hn
  set ν := c - algebraMap A B f with hν
  have hc : c = algebraMap A B f + ν := by rw [hν]; ring
  have key : ∀ x : B, ∃ n : ℕ, ∃ a : A, algebraMap A B a = algebraMap A B f ^ n * x := by
    intro x
    obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj f x
    exact ⟨n, a, by rw [← hx]; ring⟩
  have key2 : ∀ x : B, ∃ n : ℕ, ∀ m, n ≤ m → ∃ a : A, algebraMap A B a = algebraMap A B f ^ m * x := by
    intro x
    obtain ⟨n, a, ha⟩ := key x
    refine ⟨n, fun m hm => ⟨f ^ (m - n) * a, ?_⟩⟩
    rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  choose n hn using fun i : ℕ => key2 (ν ^ i * g)
  let K : ℕ := (Finset.range E).sup n + E
  refine ⟨K, ?_⟩
  have hterm : ∀ i ∈ Finset.range (K + 1), ∃ a : A, algebraMap A B a =
      algebraMap A B f ^ (K - i) * ν ^ i * g * (K.choose i : B) := by
    intro i hi
    by_cases hiE : i < E
    · have h1 : n i ≤ K - i := by
        have : n i ≤ (Finset.range E).sup n := Finset.le_sup (Finset.mem_range.2 hiE)
        omega
      obtain ⟨a, ha⟩ := hn i _ h1
      refine ⟨a * (K.choose i : A), ?_⟩
      rw [map_mul, ha, map_natCast]
      ring
    · refine ⟨0, ?_⟩
      have : ν ^ i = 0 := pow_eq_zero_of_le (not_lt.1 hiE) hE
      rw [this]; simp
  choose! a ha using hterm
  refine ⟨∑ i ∈ Finset.range (K + 1), a i, ?_⟩
  rw [map_sum, Finset.sum_congr rfl ha, hc, add_comm (algebraMap A B f), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  ring
end GlobalTheory.CompanionTheory.FormalAlg.Lift
