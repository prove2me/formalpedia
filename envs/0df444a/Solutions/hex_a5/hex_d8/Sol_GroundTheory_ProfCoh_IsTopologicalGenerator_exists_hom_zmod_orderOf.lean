-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsTopologicalGenerator.exists_hom_zmod_orderOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:44.007649+00:00
-- url     : https://prove2.me/submissions/ed572085-1862-40b0-be96-a9d3eb55986a

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_20.hex_66.Thm_GroundTheory_ProfCoh_IsTopologicalGenerator_exists_zpow_mk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
namespace GroundTheory.ProfCoh
namespace IsTopologicalGenerator
theorem _root_.solution {σ : G} (hσ : IsTopologicalGenerator σ) (U : Subgroup G)
    [U.Normal] (hU : IsOpen (U : Set G)) :
    ∃ φ : G →* Multiplicative (ZMod (orderOf (QuotientGroup.mk σ : G ⧸ U))),
      U ≤ φ.ker ∧ φ σ = Multiplicative.ofAdd 1 := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  set τ : G ⧸ U := QuotientGroup.mk σ with hτ
  set L := orderOf τ with hL
  let f : ℤ →+ Additive (G ⧸ U) := zmultiplesHom (Additive (G ⧸ U)) (Additive.ofMul τ)
  have hf : f (L : ℤ) = 0 := by
    change (L : ℤ) • Additive.ofMul τ = 0
    rw [natCast_zsmul, ← ofMul_pow, hL, pow_orderOf_eq_one, ofMul_one]
  let ψ : ZMod L →+ Additive (G ⧸ U) := ZMod.lift L ⟨f, hf⟩
  have hψ : ∀ m : ℤ, ψ (m : ZMod L) = Additive.ofMul (τ ^ m) := fun m => by
    change ZMod.lift L ⟨f, hf⟩ (m : ZMod L) = _
    rw [ZMod.lift_coe]
    change m • Additive.ofMul τ = _
    rw [← ofMul_zpow]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    rw [hψ, ← ofMul_one, Additive.ofMul.injective.eq_iff] at hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact orderOf_dvd_iff_zpow_eq_one.2 hk
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨m, hm⟩ := hσ.exists_zpow_mk_eq U hU (Additive.toMul y)
    exact ⟨m, by rw [hψ, hm]; rfl⟩
  let e : ZMod L ≃+ Additive (G ⧸ U) := AddEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  let φ : G →* Multiplicative (ZMod L) :=
    (AddMonoidHom.toMultiplicativeRight e.symm.toAddMonoidHom).comp (QuotientGroup.mk' U)
  refine ⟨φ, fun u hu => ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (e.symm (Additive.ofMul (QuotientGroup.mk u : G ⧸ U))) = 1
    rw [(QuotientGroup.eq_one_iff u).2 hu, ofMul_one, map_zero, ofAdd_zero]
  · change Multiplicative.ofAdd (e.symm (Additive.ofMul τ)) = _
    congr 1
    rw [AddEquiv.symm_apply_eq]
    change Additive.ofMul τ = ψ 1
    have h1 := hψ 1
    rw [Int.cast_one, zpow_one] at h1
    exact h1.symm
end IsTopologicalGenerator
end GroundTheory.ProfCoh
