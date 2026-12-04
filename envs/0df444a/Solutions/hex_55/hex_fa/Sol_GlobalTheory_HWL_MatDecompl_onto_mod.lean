-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.onto_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:32:04.978931+00:00
-- url     : https://prove2.me/submissions/616d5ec3-c246-4886-a73f-c0cefd9343f9

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_HWL_MatDecompl_NearM_add
import Theorems.hex_c9.hex_eb.Thm_GlobalTheory_HWL_MatDecompl_NearM_of_smul
import Theorems.hex_f7.hex_b1.Thm_GlobalTheory_HWL_MatDecompl_NearM_mono
import Theorems.hex_90.hex_86.Thm_GlobalTheory_HWL_MatDecompl_contract
import Theorems.hex_11.hex_36.Thm_GlobalTheory_HWL_MatDecompl_opT_apply
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_HWL_MatDecompl_near_opT
import Theorems.hex_b8.hex_e6.Thm_GlobalTheory_HWL_MatDecompl_opT_mem
import Theorems.hex_74.hex_02.Thm_GlobalTheory_HWL_MatDecompl_exists_of_mem_modSub
import Theorems.hex_ae.hex_a8.Thm_GlobalTheory_HWL_MatDecompl_exists_approx
import Theorems.hex_39.hex_77.Thm_P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_a5.hex_e0.Thm_GlobalTheory_Decompl_Near_mono
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_76.hex_fc.Thm_GlobalTheory_FrobDescent_io_mem
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
variable {τ : A} (hτ : ι τ = t) (ht : IsUnit t) (hp : 2 ≤ p) {φ : R →+* R}
  (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x)) {S : Subring R}
  (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
  (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) → (∀ i, Near ι p t (i + k) (f i)) →
    ∃ x ∈ S, ∀ m, Near ι p t (m + k) (x - ∑ i ∈ Finset.range m, f i))
  (hφS : ∀ x ∈ S, φ x ∈ S) {io : E →+* R} (hioS : ∀ e, io e ∈ S)
  (hD : ∀ x ∈ modSub io p, φ x ∈ modSub io p)
  (hpole : ∀ x, ∃ k, Near ι p t 0 (t ^ k * x))
  (h2 : ∀ x ∈ S, ∀ m, ∃ u ∈ perfSub φ (modSub io p) hD, Near ι p t m (x - u))
include hτ ht hp h3 meet comp hφS hioS hpole h2
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution (a b : Matrix n n E) (y : Matrix n n R) (hy : y ∈ matS S) :
    ∃ z ∈ matS S, y - (z - opT φ (io.mapMatrix a) (io.mapMatrix b) z) ∈ matS (modSub io p) := by
  obtain ⟨K, ha, hb⟩ := exists_pole₂ hτ hpole (io.mapMatrix a) (io.mapMatrix b)
  have hT := near_opT hτ ht hp h3 ha hb
  have hTS := opT_mem hφS (show io.mapMatrix a ∈ matS S from fun i j => hioS _)
    (show io.mapMatrix b ∈ matS S from fun i j => hioS _)
  obtain ⟨N, u, hN, hu⟩ := exists_approx (X := y) fun i j => h2 _ (hy i j) (2 * K + 1)
  induction N generalizing y u with
  | zero =>
    obtain ⟨e, r, her⟩ := exists_of_mem_modSub (X := u) hN
    have h : NearM ι p t (2 * K + 1) (y - io.mapMatrix e) := by
      have := hu.add (NearM.of_smul _ r)
      rw [her] at this
      convert this using 1
      abel
    obtain ⟨z, hzS, -, r', hr'⟩ := contract hτ meet comp _ _ hT hTS _
      (sub_mem hy (show io.mapMatrix e ∈ matS S from fun i j => hioS _)) h
    refine ⟨z, hzS, ?_⟩
    have : y - (z - opT φ (io.mapMatrix a) (io.mapMatrix b) z) =
        io.mapMatrix e + (p : R) • (-r') := by
      linear_combination (norm := module) -hr'
    rw [this]
    exact fun i j => ⟨e i j, -r' i j, rfl⟩
  | succ N ih =>
    have h : (φ ^ N).mapMatrix (opT φ (io.mapMatrix a) (io.mapMatrix b) u) ∈
        matS (modSub io p) := by
      rw [opT_apply, map_mul, map_mul]
      exact mul_mem (mul_mem (fun i j => pow_mem_of_le hD (Nat.zero_le N) (io_mem io p _)) hN)
        fun i j => pow_mem_of_le hD (Nat.zero_le N) (io_mem io p _)
    obtain ⟨z, hz, h'⟩ := ih _ (hTS y hy) _ h (by
      rw [← map_sub]
      exact (hT 0 _ (by rw [zero_add]; exact hu)).mono hτ (by omega))
    refine ⟨y + z, add_mem hy hz, ?_⟩
    rw [map_add]
    convert h' using 1
    abel
end GlobalTheory.HWL.MatDecompl
