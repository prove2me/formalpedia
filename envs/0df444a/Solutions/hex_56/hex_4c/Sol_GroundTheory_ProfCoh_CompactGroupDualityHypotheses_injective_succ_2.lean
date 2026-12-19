-- Prove2me | solution 2 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.injective_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:57:23.138238+00:00
-- url     : https://prove2.me/submissions/644142dd-c08f-4a53-ac66-ae8d06e48f49

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_2d.hex_d7.Thm_P2M_GroundTheory_ProfCoh_compactRes_exact__1c5b357bc386
import Theorems.hex_b7.hex_3a.Thm_GroundTheory_ProfCoh_eq_zero_of_neg_neg_one_pow_zsmul
import Theorems.hex_56.hex_74.Thm_P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
import Theorems.hex_b6.hex_ac.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_finite_D
import Theorems.hex_e7.hex_b9.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_nsmul_D
import Theorems.hex_5a.hex_98.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_exists_devissage
import Theorems.hex_0b.hex_6d.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_exists_devissage
import Theorems.hex_95.hex_2b.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_finite_D
import Theorems.hex_40.hex_50.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_nsmul_D
import Theorems.hex_69.hex_ea.Thm_GroundTheory_ProfCoh_compactDualityMap_cohomologyMap
import Theorems.hex_12.hex_9a.Thm_GroundTheory_ProfCoh_dualShortComplex_shortExact
import Theorems.hex_01.hex_4a.Thm_GroundTheory_ProfCoh_nsmul_compactCohomologyRes_eq_zero
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero
import Theorems.hex_c6.hex_9f.Thm_GroundTheory_ProfCoh_zmod_exists_comp_eq_of_ker_le
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
variable {r s : ℕ} (h₁ : r + 1 + s = 3) (h₀ : r + (s + 1) = 3)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution
    (ih : ∀ (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M], (∀ m : M, n • m = 0) →
      Function.Bijective (compactDualityMap φ D h₀ t M))
    (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) :
    Function.Injective (compactDualityMap φ D h₁ t M) := by
  have := H.finite_D
  obtain ⟨I, Q, _, _, _, _, i, p, w, hS, hnI, hnQ, hI⟩ := H.exists_devissage M hM
  let S := ShortComplex.mk i p w
  have hT : (dualShortComplex D S).ShortExact :=
    dualShortComplex_shortExact H.nonempty_addEquiv hS hnI
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : compactDualityMap φ D h₁ t I ((cohomologyMap i (r + 1)).hom x) = 0 := by
    ext y
    rw [compactDualityMap_cohomologyMap φ D h₁ t i x y, hx]
    rfl
  have hix : (cohomologyMap i (r + 1)).hom x = 0 :=
    (injective_iff_map_eq_zero _).1 (hI h₁).1 _ h1
  obtain ⟨q, hq⟩ :=
    (ShortComplex.moduleCat_exact_iff _).1 (cohomology_exact₁ hS r (r + 1) rfl) x hix
  have hker : ((compactCohomologyResMap φ (dualMap D p) (s + 1)).hom.toAddMonoidHom).ker ≤
      (compactDualityMap φ D h₀ t Q q).ker := by
    intro z hz
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (compactRes_exact₁ φ hT s) z hz
    rw [AddMonoidHom.mem_ker, ← hy]
    have e := compactDualityMap_δ φ D t hS hT h₁ h₀ q y
    change compactDualityMap φ D h₁ t M ((δ hS r (r + 1) rfl).hom q) y = _ at e
    rw [hq, hx, AddMonoidHom.zero_apply] at e
    exact eq_zero_of_neg_neg_one_pow_zsmul s e.symm
  obtain ⟨ψ, hψ⟩ := zmod_exists_comp_eq_of_ker_le
    (nsmul_compactCohomologyRes_eq_zero φ (nsmul_dualRep_eq_zero H.nsmul_D) (s + 1)) _ _ hker
  obtain ⟨v, hv⟩ := (ih I hnI).2 ψ
  have hpv : (cohomologyMap p r).hom v = q := by
    apply (ih Q hnQ).1
    ext z
    rw [compactDualityMap_cohomologyMap φ D h₀ t p v z, hv, ← hψ]
    rfl
  rw [← hq, ← hpv]
  exact congrArg (fun F => F.hom v) (comp_δ hS r (r + 1) rfl)
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
