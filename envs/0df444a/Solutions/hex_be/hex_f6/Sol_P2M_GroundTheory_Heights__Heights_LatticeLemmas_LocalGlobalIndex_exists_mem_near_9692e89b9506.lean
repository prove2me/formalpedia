-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_mem_near_9692e89b9506
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:32:48.82417+00:00
-- url     : https://prove2.me/submissions/a7caabd2-56b9-40b6-890d-f8eb8bd922d3

import Mathlib
import Definitions.hex_1b.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsLocalGlobalIndex
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_c0.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalGlobalIndex
import Theorems.hex_1e.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LocalGlobalIndex_exists_approx_finset_ee978752f545
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_fc.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_span_46038ed9ecad
import Theorems.hex_0f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_toLocal_smul__f62ff8089984
import Theorems.hex_4c.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_localLattice_span_d9c3f7370b5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
theorem _root_.solution (L : Submodule (𝓞 K) V) (hL : L.FG) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (N : 𝓞 K) (hN : N ≠ 0) (y : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V)
    (hy : ∀ v ∈ T, y v ∈ localLattice v L) :
    ∃ x ∈ L, ∀ v ∈ T, ∃ w ∈ localLattice v L,
      toLocal v x - y v = algebraMap K (v.adicCompletion K) (N : K) • w := by
  classical
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hL
  have hLv : ∀ v : HeightOneSpectrum (𝓞 K), localLattice v L =
      span (v.adicCompletionIntegers K) (Set.range fun i => toLocal v (g i)) := fun v => by
    rw [← hg, LatticeOfLocalisations.localLattice_span, ← Set.range_comp]
    rfl
  have hc : ∀ v ∈ T, ∃ cc : Fin n → v.adicCompletionIntegers K,
      ∑ i, cc i • toLocal v (g i) = y v := by
    intro v hv
    have h := hy v hv
    rw [hLv v] at h
    exact (mem_span_range_iff_exists_fun _).mp h
  choose! cc hcc using hc
  have ha : ∀ i, ∃ a : 𝓞 K, ∀ v ∈ T, ∃ o ∈ v.adicCompletionIntegers K,
      algebraMap K (v.adicCompletion K) (a : K) - (cc v i : v.adicCompletion K) =
        algebraMap K (v.adicCompletion K) (N : K) * o :=
    fun i => exists_approx_finset T N hN (fun v => (cc v i : v.adicCompletion K))
      fun v _ => (cc v i).2
  choose a hav using ha
  refine ⟨∑ i, a i • g i, sum_mem fun i _ => L.smul_mem _ (hg ▸ subset_span ⟨i, rfl⟩),
    fun v hv => ?_⟩
  choose o ho hov using fun i => hav i v hv
  refine ⟨∑ i, (⟨o i, ho i⟩ : v.adicCompletionIntegers K) • toLocal v (g i), ?_, ?_⟩
  · rw [hLv v]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · rw [← hcc v hv, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LatticeOfLocalisations.toLocal_smul', ← algebraMap_smul (v.adicCompletion K) (cc v i),
      ← algebraMap_smul (v.adicCompletion K) (⟨o i, ho i⟩ : v.adicCompletionIntegers K),
      smul_smul]
    convert congrArg (· • toLocal v (g i)) (hov i) using 1
    · exact (sub_smul (algebraMap K (v.adicCompletion K) (a i : K)) (cc v i : v.adicCompletion K)
        (toLocal v (g i))).symm
    · rfl
end GroundTheory.Heights₂.Heights.LatticeLemmas.LocalGlobalIndex
