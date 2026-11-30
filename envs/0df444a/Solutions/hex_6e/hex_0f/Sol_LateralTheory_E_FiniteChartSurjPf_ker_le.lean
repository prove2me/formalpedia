-- Prove2me | solution 1 for LateralTheory.E.FiniteChartSurjPf.ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:55.768336+00:00
-- url     : https://prove2.me/submissions/e4e75524-38c8-4d90-ae7d-e6b3e4e72952

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.FiniteChartSurjPf
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.FormallyUnramified A A']
    (I : Ideal A) (φ : A' →ₐ[A] A ⧸ I) :
    RingHom.ker φ ≤ RingHom.ker φ ^ 2 ⊔ I.map (algebraMap A A') := by
  set K := RingHom.ker φ with hKdef
  set N : Ideal A' := K ^ 2 ⊔ I.map (algebraMap A A') with hN
  let Q : Ideal (A' ⧸ N) := K.map (Ideal.Quotient.mk N)
  have hQ : Q ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left hx
  have hmemK : ∀ x : A', ∀ a : A, φ x = Ideal.Quotient.mk I a → x - algebraMap A A' a ∈ K := by
    intro x a h
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, h]
    simp [Ideal.Quotient.algebraMap_eq]
  let g : A ⧸ I →ₐ[A] A' ⧸ N := Ideal.Quotient.liftₐ I (Algebra.ofId A (A' ⧸ N)) (by
    intro a ha
    rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A A' (A' ⧸ N), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha))
  have key : (Ideal.Quotient.mkₐ A Q).comp (Ideal.Quotient.mkₐ A N) =
      (Ideal.Quotient.mkₐ A Q).comp (g.comp φ) := by
    ext x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (φ x)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [← ha]
    have : g (Ideal.Quotient.mk I a) = Ideal.Quotient.mk N (algebraMap A A' a) := by
      rfl
    rw [this, Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ (hmemK x a ha.symm)
  have := Algebra.FormallyUnramified.comp_injective Q hQ key
  intro k hk
  have h1 := congrArg (fun f => f k) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
  have hk' : φ k = 0 := hk
  rw [hk', map_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1
end LateralTheory.E.FiniteChartSurjPf
