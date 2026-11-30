-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.star_mem_ipow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:13.909338+00:00
-- url     : https://prove2.me/submissions/13bac29e-26ae-411c-8b6e-9ca21330d377

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_9d.hex_6d.Thm_GlobalTheory_DegCnt_MidLayer_star_mem_one
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_5b.Thm_GlobalTheory_DegCnt_Absorb_star_mem_one
import Theorems.hex_00.hex_eb.Thm_GlobalTheory_UnimodQuot_mem_one_iff
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
namespace GlobalTheory.DegCnt.MidLayer
section Lattice
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Lattice
section Ideals
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
private theorem geo_lemma_2 {K : Type} [Field K] [StarRing K] {𝔡 : Ideal (𝓞 K)}
    (hs : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : K) = star (x : K)) (m : ℕ) :
    ∀ x ∈ 𝔡 ^ m, ∃ y ∈ 𝔡 ^ m, (y : K) = star (x : K) := by
  induction m with
  | zero =>
    intro x _
    have h1 : star (x : K) ∈ (1 : Submodule (𝓞 K) K) := star_mem_one (Submodule.mem_one.2 ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 h1
    exact ⟨y, by simp, hy⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨a', ha', e1⟩ := ih a ha
      obtain ⟨b', hb', e2⟩ := hs b hb
      refine ⟨a' * b', Ideal.mul_mem_mul ha' hb', ?_⟩
      have c1 : ((a' * b' : 𝓞 K) : K) = (a' : K) * b' := map_mul (algebraMap (𝓞 K) K) a' b'
      have c2 : ((a * b : 𝓞 K) : K) = (a : K) * b := map_mul (algebraMap (𝓞 K) K) a b
      rw [smul_eq_mul, c1, c2, e1, e2, star_mul']
    · rintro x y ⟨x', hx', e1⟩ ⟨y', hy', e2⟩
      refine ⟨x' + y', add_mem hx' hy', ?_⟩
      have c1 : ((x' + y' : 𝓞 K) : K) = (x' : K) + y' := map_add (algebraMap (𝓞 K) K) x' y'
      have c2 : ((x + y : 𝓞 K) : K) = (x : K) + y := map_add (algebraMap (𝓞 K) K) x y
      rw [c1, c2, e1, e2, star_add]
end Ideals
section Geometry
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
end Geometry
end GlobalTheory.DegCnt.MidLayer
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution {𝔡 : Ideal (𝓞 K)} (h : 𝔡 ≠ ⊥) (hs : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : K) = star (x : K))
    (n : ℤ) {t : K} (ht : t ∈ ipow 𝔡 n) : star t ∈ ipow 𝔡 n := by
  unfold ipow at ht ⊢
  rw [FractionalIdeal.mem_coe] at ht ⊢
  have hI : ((𝔡 : FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 h
  have hA : ∀ m : ℕ, ∀ t : K, t ∈ (𝔡 : FractionalIdeal (𝓞 K)⁰ K) ^ m →
      star t ∈ (𝔡 : FractionalIdeal (𝓞 K)⁰ K) ^ m := by
    intro m t ht
    rw [← FractionalIdeal.coeIdeal_pow, FractionalIdeal.mem_coeIdeal] at ht ⊢
    obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨y, hy, e⟩ := geo_lemma_2 hs m x hx
    exact ⟨y, hy, e⟩
  have hone : ∀ t : K, t ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) → star t ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    intro t ht
    rw [FractionalIdeal.mem_one_iff] at ht ⊢
    obtain ⟨x, rfl⟩ := ht
    have := star_mem_one (K := K) (Submodule.mem_one.2 ⟨x, rfl⟩)
    exact Submodule.mem_one.1 this
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at ht ⊢
    exact hA m t ht
  · rw [zpow_neg, zpow_natCast] at ht ⊢
    rw [FractionalIdeal.mem_inv_iff (pow_ne_zero m hI)] at ht ⊢
    intro y hy
    have h1 := hone _ (ht (star y) (hA m y hy))
    rwa [star_mul, star_star, mul_comm] at h1
end GlobalTheory.DegCnt.MidLayer
