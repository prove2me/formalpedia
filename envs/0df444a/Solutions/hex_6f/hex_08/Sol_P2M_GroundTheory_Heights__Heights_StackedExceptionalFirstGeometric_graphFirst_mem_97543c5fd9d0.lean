-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphFirst_mem_97543c5fd9d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:06.36917+00:00
-- url     : https://prove2.me/submissions/6cdf84cb-384d-4eae-b46c-cc2cf6d9e418

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
import Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
import Theorems.hex_69.hex_74.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
import Theorems.hex_6c.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_X_5039f75a0c45
import Theorems.hex_b8.hex_53.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
import Theorems.hex_07.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
import Theorems.hex_9a.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_zero_d26033623c82
import Theorems.hex_30.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
import Theorems.hex_d9.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
import Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
import Theorems.hex_21.hex_07.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
import Theorems.hex_f7.hex_36.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a
import Theorems.hex_6d.hex_71.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F F' : HermLattice K i} (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {V W : Ideal (MRing (stackedBlocks T))}
    (hV : stackedBase b' a ≤ V) {c : T} (hc : graphFirst c ∉ V) (hVW : V ≤ W) (hcW : graphFirst c ∈ W)
    (hW : W.IsPrime) (t : T) : graphFirst t ∈ W := by
  have hΓ : stackedGraph b' a ≤ V := le_trans le_sup_left hV
  have haX : ∀ s, C (a s) * graphFirst s ∈ V := fun s =>
    hV (Ideal.mem_sup_right (Ideal.subset_span ⟨s, rfl⟩))
  have hcomb : ∀ n : T → ℤ, ∑ s, C (n s * a s) * graphFirst s ∈ V := fun n =>
    Ideal.sum_mem _ fun s _ => by rw [C_mul, mul_assoc]; exact V.mul_mem_left _ (haX s)

  have hnd : (b' c : Fin i → K) ∉ dualLattice F := by
    intro h
    obtain ⟨n, hn⟩ := exists_coeff_stacked hab h
    have hlin : IsLinAt b' (linD (fun s => n s * a s) - X ⟨(), c⟩) 0 := by
      have := (isLinAt_linD b' (fun s => n s * a s)).sub (isLinAt_X b' c)
      rwa [hn, sub_self] at this
    have hmem := hΓ (fstEmb_mem a (mem_dualIdeal_of_isLinAt_zero hlin))
    rw [map_sub, fstEmb_linD, fstEmb_X] at hmem
    apply hc
    have := V.sub_mem (hcomb n) hmem
    rwa [sub_sub_cancel] at this
  obtain ⟨l, hl⟩ := exists_sub_mem_dual hlt hcov (b' c).2 hnd (b' t).2
  obtain ⟨μ, hμ⟩ := exists_coeff b' (smul_mem_dual F' l (b' t).2)
  obtain ⟨ν, hν⟩ := exists_coeff_stacked hab hl
  set L := algebraMap (𝓞 K) K l
  have h₂ : IsLinAt b' (X ⟨(), t⟩ - linD (fun s => ν s * a s)) (L • (b' c : Fin i → K)) := by
    have := (isLinAt_X b' t).sub (isLinAt_linD b' (fun s => ν s * a s))
    rwa [hν, sub_sub_cancel] at this
  have h₃ : IsLinAt b' (linD μ) (L • (b' t : Fin i → K)) := by
    have := isLinAt_linD b' μ
    rwa [hμ] at this
  have hrel := hVW (hΓ (fstEmb_mem a (mem_dualIdeal_of_isLinAt_quad (isLinAt_X b' t) h₂ h₃ (isLinAt_X b' c)
    (by rw [formCoord_smul, formCoord_smul]; ring))))
  rw [map_sub, map_mul, map_mul, map_sub, fstEmb_X, fstEmb_X, fstEmb_linD, fstEmb_linD] at hrel
  have h2 : graphFirst t * graphFirst t ∈ W := by
    have := W.add_mem (W.add_mem hrel (W.mul_mem_left (∑ s, C (μ s) * graphFirst s) hcW))
      (W.mul_mem_left (graphFirst t) (hVW (hcomb ν)))
    convert this using 1
    ring
  rcases hW.mem_or_mem h2 with h | h <;> exact h
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
