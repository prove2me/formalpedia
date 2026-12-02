-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_tateCompactCohomologyRes_of_two_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:49:32.424423+00:00
-- url     : https://prove2.me/submissions/2a87e162-b773-4a05-bf8d-101e06ad81bc

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
import Theorems.hex_7c.hex_50.Thm_GroundTheory_ProfCoh_eq_zero_tateCompactCohomologyRes_coind_of_two_nsmul
import Theorems.hex_71.hex_c8.Thm_GroundTheory_ProfCoh_coindUnit_comp_coindTrace
import Theorems.hex_df.hex_23.Thm_GroundTheory_ProfCoh_eq_zero_tateCompactCohomologyRes_of_retract
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer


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
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ)
    (hW : ∀ W : OpenSubgroup G, ∀ x : tateCompactCohomologyRes φ ψ
      (Rep.coind (W : Subgroup G).subtype (zmodRep.{u} (W : Subgroup G) 2)) n, x = 0)
    (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M] (h2 : ∀ m : M, 2 • m = 0)
    (x : tateCompactCohomologyRes φ ψ M n) : x = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Subgroup G := ⨅ m : M, stabilizer M.ρ m
  have hU : IsOpen (U : Set G) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun m => (isOpen_stabilizer M m).mem_nhds (one_mem _)
  let K₀ : Subgroup G := M.ρ.asGroupHom.ker
  have hUK : U ≤ K₀ := fun g hg => by
    refine (MonoidHom.mem_ker).2 (Units.ext ?_)
    rw [Representation.asGroupHom_apply]
    exact LinearMap.ext fun m => (Subgroup.mem_iInf.1 hg m : M.ρ g m = m)
  let K : OpenSubgroup G := ⟨K₀, Subgroup.isOpen_mono hUK hU⟩
  have : K₀.FiniteIndex := finiteIndex_openSubgroup K
  have : Finite (G ⧸ K₀) := Subgroup.finite_quotient_of_finiteIndex
  let P : Sylow 2 (G ⧸ K₀) := Classical.arbitrary _
  let W : OpenSubgroup G := ⟨(P : Subgroup (G ⧸ K₀)).comap (QuotientGroup.mk' K₀),
    Subgroup.isOpen_mono (fun g hg => by
      change QuotientGroup.mk' K₀ g ∈ (P : Subgroup (G ⧸ K₀))
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
      exact one_mem _) (Subgroup.isOpen_mono hUK hU)⟩
  have hidx : (W : Subgroup G).index = (P : Subgroup (G ⧸ K₀)).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K₀)
  have : (P : Subgroup (G ⧸ K₀)).FiniteIndex := Subgroup.finiteIndex_of_finite
  have hodd : ¬ 2 ∣ (W : Subgroup G).index := hidx ▸ Sylow.not_dvd_index P
  have : (W : Subgroup G).FiniteIndex := finiteIndex_openSubgroup W
  have : IsDiscreteRep (Rep.coind (W : Subgroup G).subtype (Rep.res (W : Subgroup G).subtype M)) :=
    isDiscreteRep_coind W _
  have hunit : coindUnit (W : Subgroup G) M ≫ coindTrace (W : Subgroup G) M = 𝟙 M := by
    rw [coindUnit_comp_coindTrace]
    obtain ⟨c, hc⟩ := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hodd)
    ext a
    change (W : Subgroup G).index • a = a
    rw [hc, add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add, one_smul]
  refine eq_zero_tateCompactCohomologyRes_of_retract φ ψ _ _ hunit n ?_ x
  refine eq_zero_tateCompactCohomologyRes_coind_of_two_nsmul φ ψ n W (hW W) _
    (Rep.res (W : Subgroup G).subtype M) le_rfl (fun m => h2 m) ?_
  intro w
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨QuotientGroup.mk' K₀ (w : G), w.2⟩
  refine ⟨k, ?_⟩
  have hk' : (w : G) ^ 2 ^ k ∈ K₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact congrArg Subtype.val hk
  have h1 := congrArg Units.val ((MonoidHom.mem_ker).1 hk')
  rw [Representation.asGroupHom_apply] at h1
  exact h1
end GroundTheory.ProfCoh
