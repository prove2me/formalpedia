-- Prove2me | solution 1 for GlobalTheory.HostDatumExists.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:18.474343+00:00
-- url     : https://prove2.me/submissions/e15f40af-c413-4979-b11a-756a96567f6e

import Mathlib
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_dc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldTopMaximalUnramified
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassGroupCoprimeRepresentative
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostDatumOfPlaceData
import Theorems.hex_7e.hex_ff.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_left
import Theorems.hex_e9.hex_25.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_right
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_3e.hex_69.Thm_GlobalTheory_exists_integral_ideal_in_class_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Published GlobalTheory.Mem.HD
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostDatumExists
namespace GlobalTheory.HostDatumExists
theorem _root_.solution (K : Type) [Field K] [NumberField K] {ι : Type} [Finite ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) (c : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧
      (∀ i, IsCoprime (I : Ideal (𝓞 K)) (Ideal.span {((n i : ℕ) : 𝓞 K)})) ∧
      ∀ 𝔭 ∈ S, ¬ (I : Ideal (𝓞 K)) ≤ 𝔭.asIdeal := by
  classical
  have := Fintype.ofFinite ι
  set m : Ideal (𝓞 K) := (∏ i, Ideal.span {((n i : ℕ) : 𝓞 K)}) * ∏ 𝔭 ∈ hS.toFinset, 𝔭.asIdeal with hm
  have hm0 : m ≠ ⊥ := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) (Finset.prod_ne_zero_iff.mpr fun 𝔭 _ => 𝔭.ne_bot)
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn i
  obtain ⟨I, hI, hsup⟩ := GlobalTheory.exists_integral_ideal_in_class_coprime K m hm0 c
  refine ⟨I, hI, fun i => ?_, fun 𝔭 h𝔭 hle => 𝔭.isPrime.ne_top ?_⟩
  · rw [Ideal.isCoprime_iff_sup_eq, ← top_le_iff, ← hsup]
    refine sup_le_sup_left (Ideal.le_of_dvd (Dvd.dvd.mul_right ?_ _)) _
    exact Finset.dvd_prod_of_mem (fun i => Ideal.span {((n i : ℕ) : 𝓞 K)}) (Finset.mem_univ i)
  · have h : m ≤ 𝔭.asIdeal :=
      Ideal.le_of_dvd (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem (fun q : HeightOneSpectrum (𝓞 K) => q.asIdeal) (hS.mem_toFinset.mpr h𝔭)) _)
    exact top_le_iff.mp (hsup ▸ sup_le hle h)
end GlobalTheory.HostDatumExists
