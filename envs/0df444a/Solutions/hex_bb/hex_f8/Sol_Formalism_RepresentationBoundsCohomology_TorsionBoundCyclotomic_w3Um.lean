-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.w3Um
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:52:55.161056+00:00
-- url     : https://prove2.me/submissions/8c35c815-8d07-41e1-8de3-6621530c42f1

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
import Theorems.hex_db.hex_65.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mem_smul_top_of
import Theorems.hex_e7.hex_56.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_coord_of_mem
import Theorems.hex_36.hex_73.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_frobenius_power_congruence_holds
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : GammaIterateMatrixCongruence := by
  intro ℓ hℓ As R _ _ σ πs ϑ z ϖ ϖ' r s n G h0 h1 hG hπ hϖ' hz hϖ hdiv i j
  set I : Ideal As := Ideal.span {(ℓ : As), πs} with hI
  have hsl : ∀ (a : As) (v : Fin r → As), gamN σ G (a • v) = σ a • gamN σ G v := by
    intro a v
    ext k
    simp [gamN, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have hW3 : ∀ v : Fin r → As, gamN σ G v - v ∈ I • (⊤ : Submodule As (Fin r → As)) := by
    intro v
    apply mem_smul_top_of
    intro k
    have e : (gamN σ G v - v) k = ∑ t, ((σ (v t) - v t) * G t k + v t * (G - 1) t k) := by
      have e1 : v k = ∑ t, v t * (1 : Matrix (Fin r) (Fin r) As) t k := by
        simp [Matrix.one_apply]
      have e2 : (gamN σ G v - v) k = ∑ t, σ (v t) * G t k - v k := rfl
      rw [e2]
      conv_lhs => rw [e1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.sub_apply]; ring
    rw [e]
    exact I.sum_mem fun t _ => I.add_mem (I.mul_mem_right _ (h0 _)) (I.mul_mem_left _ (hG t k))
  obtain ⟨y, z', hz', hyz⟩ := frobenius_power_congruence_holds ℓ hℓ As I σ (Fin r → As) (gamN σ G) hsl h0 h1 hW3 (s + n + 1)
    (by omega) (Pi.single i 1)
  have hone : (1 : Matrix (Fin r) (Fin r) As) i j = (Pi.single i (1 : As) : Fin r → As) j := by
    rw [Matrix.one_apply, Pi.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have hc : ((⇑(gamN σ G))^[ℓ ^ (s + n + 1)] (Pi.single i 1)) j
      - (1 : Matrix (Fin r) (Fin r) As) i j = (ℓ : As) ^ 2 * y j + z' j := by
    rw [hone]
    have := congrFun hyz j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at this
    rw [this, nsmul_eq_mul]; push_cast; ring
  rw [hc, map_add, map_mul, map_pow, map_natCast]
  apply dvd_add
  · apply Dvd.dvd.mul_right
    rw [pow_two]
    exact mul_dvd_mul hz hϖ
  · have e : s + n + 1 - 1 = s + n := rfl
    rw [e] at hz'
    have hm : ϑ (z' j) ∈ Ideal.map ϑ (I ^ (ℓ ^ (s + n))) :=
      Ideal.mem_map_of_mem ϑ (coord_of_mem _ z' hz' j)
    have hle : Ideal.map ϑ I ≤ Ideal.span {ϖ'} := by
      rw [hI, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl
      · rw [map_natCast]; exact Ideal.mem_span_singleton.2 hϖ'
      · rw [hπ]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.map_pow] at hm
    have hm2 := Ideal.pow_right_mono hle (ℓ ^ (s + n)) hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm2
    exact dvd_trans hdiv hm2
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
