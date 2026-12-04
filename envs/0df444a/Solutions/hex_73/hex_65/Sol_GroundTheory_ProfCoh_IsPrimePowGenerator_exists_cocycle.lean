-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsPrimePowGenerator.exists_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:15.320695+00:00
-- url     : https://prove2.me/submissions/e9d5e21e-4e8f-474b-a570-fc478e410659

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_a5.hex_d8.Thm_GroundTheory_ProfCoh_IsTopologicalGenerator_exists_hom_zmod_orderOf
import Theorems.hex_b5.hex_f8.Thm_GroundTheory_ProfCoh_IsTopologicalGenerator_exists_cocycle_of_hom
import Theorems.hex_e4.hex_16.Thm_GroundTheory_ProfCoh_mul_pow_dvd_of_dvd_of_pow_add_dvd
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}
namespace GroundTheory.ProfCoh
namespace IsPrimePowGenerator
theorem _root_.solution (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    {A : Rep.{u} k G} [IsDiscreteRep A] (a : A) {e : ℕ} (ha : ℓ ^ e • a = 0) :
    ∃ f : (Fin 1 → G) → A, IsLocallyConstant f ∧ (inhomogeneousCochains.d A 1).hom f = 0 ∧
      f (fun _ => σ) = a := by
  obtain ⟨U₀, hU₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_stabilizer A a) (stabilizer A.ρ a).one_mem
  have : Finite (G ⧸ (U₀ : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ U₀.isOpen'
  set N := orderOf (QuotientGroup.mk σ : G ⧸ (U₀ : Subgroup G)) with hNdef
  have hN : 0 < N := orderOf_pos _
  have hσN : σ ^ N ∈ stabilizer A.ρ a := hU₀ ((QuotientGroup.eq_one_iff _).1 (by
    rw [QuotientGroup.mk_pow, hNdef, pow_orderOf_eq_one]))
  obtain ⟨χ, hχo, hχσ⟩ := hσ.exists_hom (e + N)
  let U : Subgroup G := (U₀ : Subgroup G) ⊓ χ.ker
  have hUo : IsOpen (U : Set G) := U₀.isOpen'.inter hχo
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hUo
  set L := orderOf (QuotientGroup.mk σ : G ⧸ U) with hLdef
  obtain ⟨φ, hφU, hφσ⟩ := hσ.dense.exists_hom_zmod_orderOf U hUo
  have hLU : σ ^ L ∈ U := (QuotientGroup.eq_one_iff _).1 (by
    rw [QuotientGroup.mk_pow, hLdef, pow_orderOf_eq_one])
  have hL : 0 < L := orderOf_pos _
  have h1 : N ∣ L := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hLU.1)
  have h2 : ℓ ^ (e + N) ∣ L := by
    have hk : χ (σ ^ L) = 1 := hLU.2
    rw [map_pow, hχσ, ← ofAdd_nsmul, nsmul_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff] at hk
    exact (ZMod.natCast_eq_zero_iff _ _).1 hk
  obtain ⟨c, hc⟩ := mul_pow_dvd_of_dvd_of_pow_add_dvd hℓ hN h1 h2
  have hsum : ∑ i ∈ Finset.range L, A.ρ (σ ^ i) a = 0 := by
    rw [hc, mul_assoc]
    exact sum_range_mul_eq_zero ((mem_stabilizer _ _ _).1 hσN) (by rw [mul_comm, mul_smul, ha, smul_zero])
  have : NeZero L := ⟨hL.ne'⟩
  exact hσ.dense.exists_cocycle_of_hom L φ (Subgroup.isOpen_mono hφU hUo) hφσ a (hU₀ hLU.1) hsum
end IsPrimePowGenerator
end GroundTheory.ProfCoh
