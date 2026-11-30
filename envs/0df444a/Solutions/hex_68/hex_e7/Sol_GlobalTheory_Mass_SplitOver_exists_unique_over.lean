-- Prove2me | solution 1 for GlobalTheory.Mass.SplitOver.exists_unique_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:21.245227+00:00
-- url     : https://prove2.me/submissions/053d4784-df22-4bb0-8e18-00e482d64e69

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Theorems.hex_59.hex_c1.Thm_GlobalTheory_Mass_SplitOver_cyc_iff
import Theorems.hex_4e.hex_56.Thm_GlobalTheory_Mass_SplitOver_cj_cj
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_Mass_SplitOver_mem_conj
import Theorems.hex_98.hex_1a.Thm_GlobalTheory_Mass_SplitOver_adj
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_Mass_SplitOver_smul_mem_of_gen
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_75.hex_0a.Thm_GlobalTheory_Mass_DiscOrder_lattice_between


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SplitOver
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hs hn
namespace GlobalTheory.Mass.SplitOver
theorem _root_.solution (P : Ideal (𝓞 K)) (hc : IsCoprime P (conjIdeal (K := K) P))
    (L : Submodule (𝓞 K) V) (hL : IsIntLat h L)
    (e : Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P * conjIdeal (K := K) P))) :
    ∃! M : Submodule (𝓞 K) V, Submodule.IsLattice K M ∧ IsUnimodular h M ∧ L ≤ M ∧
      Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ P)) := by
  have dl := dualLattice (𝓞 K) K V h hs hn star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨an, -, -, hint, huni⟩ := dualBasic (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  obtain ⟨p, hp, q, hq, hpq⟩ := Ideal.isCoprime_iff_exists.1 hc
  obtain ⟨x, hx, g1, g2⟩ := (cyc_iff _ _ _).1 e
  have hLD := (hint L).1 hL.2
  have hDD := (dl L hL.1).2.1
  have split : ∀ y : V, p • y + q • y = y := fun y => by rw [← add_smul, hpq, one_smul]
  have kill : ∀ a ∈ P, ∀ b ∈ conjIdeal (K := K) P, ∀ y ∈ dual h L, a • b • y ∈ L := fun a ha b hb y hy => by
    rw [← mul_smul]
    exact smul_mem_of_gen g1 g2 (Ideal.mul_mem_mul ha hb) hy
  let M : Submodule (𝓞 K) V := dual h L ⊓ L.comap (LinearMap.lsmul (𝓞 K) V p)
  have mem : ∀ y, y ∈ M ↔ y ∈ dual h L ∧ p • y ∈ L := fun y => Iff.rfl
  have hLM : L ≤ M := fun y hy => (mem y).2 ⟨hLD hy, L.smul_mem p hy⟩
  have hMD : M ≤ dual h L := inf_le_left
  have hQ : ∀ b ∈ conjIdeal (K := K) P, ∀ y ∈ dual h L, b • y ∈ M := fun b hb y hy =>
    (mem _).2 ⟨Submodule.smul_mem _ b hy, kill p hp b hb y hy⟩
  have hP : ∀ a ∈ P, ∀ y ∈ M, a • y ∈ L := fun a ha y hy => by
    rw [← split y, smul_add]
    exact L.add_mem (L.smul_mem a ((mem y).1 hy).2) (kill a ha q hq y (hMD hy))
  have hMu : IsUnimodular h M := by
    refine (huni M).2 ⟨fun y hy y' hy' => ?_, fun y hy => (mem y).2 ⟨an _ _ hLM hy, ?_⟩⟩
    · rw [← split y', map_add]
      refine Submodule.add_mem _ ?_ ?_
      · have := ((mem y').1 hy').2
        rw [← hDD, dualBasic_mem_dual] at this
        exact this y (hMD hy)
      · rw [adj]
        exact (dualBasic_mem_dual h L y').1 (hMD hy') _ (hP _ ((mem_conj P q).1 hq) y hy)
    · rw [← hDD, dualBasic_mem_dual]
      intro d hd
      rw [adj]
      exact (dualBasic_mem_dual h M y).1 hy _ (hQ _ ((mem_conj P _).2 (by rwa [cj_cj])) d hd)
  refine ⟨M, ⟨DiscOrder.lattice_between hL.1 (dl L hL.1).1 hLM hMD, hMu, hLM,
    (cyc_iff _ _ _).2 ⟨q • x, hQ q hq x hx, fun y hy => ?_, fun r => ⟨fun hr => ?_, fun hr => kill r hr q hq x hx⟩⟩⟩, ?_⟩
  · obtain ⟨r, hr⟩ := g1 y (hMD hy)
    refine ⟨r, ?_⟩
    have : y - r • q • x = p • y + q • (y - r • x) := by
      rw [smul_sub, smul_comm q r x, ← add_sub_assoc, split]
    rw [this]
    exact L.add_mem ((mem y).1 hy).2 (L.smul_mem q hr)
  · rw [← mul_smul, g2] at hr
    have : r = r * p + r * q := by rw [← mul_add, hpq, mul_one]
    rw [this]
    exact P.add_mem (P.mul_mem_left r hp) (Ideal.mul_le_left hr)
  · rintro N ⟨-, hNu, hLN, eN⟩
    obtain ⟨m, -, k1, k2⟩ := (cyc_iff _ _ _).1 eN
    have hNu' : dual h N = N := hNu
    have hMu' : dual h M = M := hMu
    have hNM : N ≤ M := fun y hy =>
      (mem y).2 ⟨an _ _ hLN (hNu'.symm ▸ hy), smul_mem_of_gen k1 k2 hp hy⟩
    refine le_antisymm hNM ?_
    rw [← hNu', ← hMu']
    exact an _ _ hNM
end GlobalTheory.Mass.SplitOver
