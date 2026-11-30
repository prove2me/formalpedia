-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.blockB_mul_blockA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:09.831134+00:00
-- url     : https://prove2.me/submissions/6c57b3df-9e89-4a98-a37b-f6b80beee73b

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Theorems.hex_7d.hex_b3.Thm_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_50.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_exists_blockB_eq_smul
import Theorems.hex_62.hex_8a.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_indGL
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsAdmissible σ) [σ.IsIrreducible] {α : ℂ} (hα0 : α ≠ 0)
    (hα : ∀ v, σ (centralUnif F m, 1) v = α • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual σ),
      ∃ C : Set (GL (Fin m) F), IsCompact C ∧
        ∀ g, ℓ (σ (g, 1) v) ≠ 0 → ∃ j : ℤ, centralUnif F m ^ j * g ∈ C)
    (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {s : ℂ} (hs : ‖α * qs F s ^ m‖ < 1)
    (hs' : ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖)
    {r₀ : ℕ} {K₀' : Subgroup H} (hK₀'c : IsCompact (K₀' : Set H)) (hK₀'o : IsOpen (K₀' : Set H))
    {v₀ : W} (hv₀ : v₀ ∈ fixedVectors σ ((congruenceSubgroup F m r₀).prod K₀'))
    {ℓ₀ : Module.Dual ℂ W} (hℓ₀ : ℓ₀ ∈ smoothVectors (Representation.dual σ))
    {Φ : Matrix (Fin m) (Fin m) F → ℂ} (hΦ : IsSchwartzBruhat Φ) (v : W) {ℓ : Module.Dual ℂ W}
    (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) :
    blockB μ σ (localMatrixFourier ψ Φ) v ℓ s *
        blockA μ σ (indGL (congruenceSubgroup F m r₀ : Set (GL (Fin m) F))) v₀ ℓ₀ s =
      blockB μ σ (localMatrixFourier ψ (indGL (congruenceSubgroup F m r₀ : Set (GL (Fin m) F))))
          v₀ ℓ₀ s * blockA μ σ Φ v ℓ s := by
  obtain ⟨r, hr, K', hK'le, hK'c, hK'o, hv⟩ := exists_fixed_prod hσ.1 v r₀ K₀' hK₀'c hK₀'o
  obtain ⟨c, hc⟩ := exists_blockB_eq_smul hσ hα0 hα hsupp μ hψ hψ1 hs hs'
    (isCompact_congruenceSubgroup F m r) (isOpen_congruenceSubgroup F m r)
    (congruenceSubgroup_le F m r) hK'c hK'o
  have hv₀' : v₀ ∈ fixedVectors σ ((congruenceSubgroup F m r).prod K') := by
    refine mem_fixedVectors.2 fun k hk => mem_fixedVectors.1 hv₀ k ?_
    obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hk
    exact Subgroup.mem_prod.2 ⟨congruenceSubgroup_antitone F m hr h1, hK'le h2⟩
  have he₀ := isSchwartzBruhat_indGL (isCompact_congruenceSubgroup F m r₀)
    (isOpen_congruenceSubgroup F m r₀)
  have h1 := hc Φ hΦ v hv ℓ hℓ
  have h2 := hc _ he₀ v₀ hv₀' ℓ₀ hℓ₀
  have hμK : ((μ.real (congruenceSubgroup F m r : Set (GL (Fin m) F)) : ℝ) : ℂ) ≠ 0 := by
    have : μ.real (congruenceSubgroup F m r : Set (GL (Fin m) F)) ≠ 0 := by
      rw [measureReal_ne_zero_iff ((isCompact_congruenceSubgroup F m r).measure_lt_top.ne)]
      exact ((isOpen_congruenceSubgroup F m r).measure_pos μ ⟨1, one_mem _⟩).ne'
    exact_mod_cast this
  apply mul_left_cancel₀ hμK
  linear_combination (blockA μ σ (indGL (congruenceSubgroup F m r₀ : Set (GL (Fin m) F))) v₀ ℓ₀ s) *
    h1 - (blockA μ σ Φ v ℓ s) * h2
end GroundTheory.Automorphic.GodementJacquet
