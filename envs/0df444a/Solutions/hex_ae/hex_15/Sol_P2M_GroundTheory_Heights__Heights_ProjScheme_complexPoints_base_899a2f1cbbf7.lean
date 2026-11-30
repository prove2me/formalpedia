-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_complexPoints_base_899a2f1cbbf7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:45:18.716791+00:00
-- url     : https://prove2.me/submissions/174834b1-abd2-46a4-903e-20349ebf149f

import Mathlib
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Theorems.hex_32.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_mem_baseSection_95a27e8332a9
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_4c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_mem_projPoint_c1b647c5ed52
import Theorems.hex_5f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_projPoint_ext_b66146dd91c6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization NumberField
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable (A : Type u) [CommRing A] (N : ℕ)
variable {A N}
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (ρ : A →+* ℂ) :
    (base A N).complexPoints ρ =
      {Projectivization.mk ℂ (Pi.single 0 1) (by simp [funext_iff, Pi.single_apply])} := by
  have hval : ∀ f : MvPolynomial (Fin (N + 1)) A,
      evalAt ρ (Pi.single 0 1) f = ρ (MvPolynomial.eval (Pi.single 0 1) f) := by
    intro f
    rw [evalAt, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    funext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  ext v
  induction v using Projectivization.ind with
  | h w hw =>
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp⟩
      have hzero : ∀ j, j ≠ 0 → w j = 0 := by
        intro j hj
        have h1 : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) A) ∈ ((baseSection A N).base p).asHomogeneousIdeal := by
          rw [mem_baseSection p (ProjSpace.X_mem j), eval_X, Pi.single_eq_of_ne hj]
          exact zero_mem _
        change (baseSection A N).base p = _ at hp
        rw [hp, mem_projPoint ρ w hw (ProjSpace.X_mem j)] at h1
        simpa using h1
      have h0 : w 0 ≠ 0 := by
        intro h
        exact hw (funext fun j => by by_cases hj : j = 0 <;> simp_all)
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (w 0) h0, ?_⟩
      funext j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hzero j hj, hj]
    · intro hv
      rw [hv]
      let p : Spec (.of A) := (⟨RingHom.ker ρ, RingHom.ker_isPrime ρ⟩ : PrimeSpectrum A)
      refine ⟨p, ?_⟩
      refine projPoint_ext fun d f hf => ?_
      change f ∈ ((baseSection A N).base p).asHomogeneousIdeal ↔ _
      rw [mem_baseSection _ hf, mem_projPoint ρ _ _ hf, hval]
      exact RingHom.mem_ker
end GroundTheory.Heights₂.Heights.ProjScheme
