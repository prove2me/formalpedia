-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:51.479353+00:00
-- url     : https://prove2.me/submissions/dfdeda4d-b5a5-4db4-82b8-36c723a9d2b6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_45.hex_74.Thm_GlobalTheory_AdeleBaseChange_sum_coord
import Theorems.hex_65.hex_69.Thm_GlobalTheory_AdeleBaseChange_exists_coord_denom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_8e.hex_ac.Thm_GlobalTheory_AdLat_integral_finiteAdele_complete_separated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV Formalism.UG Formalism.UG.P
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution (x : ℕ → AfE F E) (hx : ∀ N, x N ∈ RInt F E)
    (h : ∀ N m : ℕ, 0 < N → 0 < m → ∃ w ∈ RInt F E, x (N * m) = x N + N • w) :
    ∃ D : ℕ, 0 < D ∧ ∃ y : AfE F E, ∀ N : ℕ, 0 < N → ∃ w ∈ RInt F E, y = D • x N + N • w := by
  classical
  obtain ⟨D, hD, hc⟩ := exists_coord_denom F E
  obtain ⟨M, hM, hb⟩ := exists_nat_mul_integral (Finset.univ.image (Module.finBasis F E))
  choose o ho using fun i => hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have key : ∀ i, ∃ y : FiniteAdeleRing (𝓞 F) F, ∀ N : ℕ, 0 < N → ∃ a : FiniteAdeleRing (𝓞 F) F,
      (∀ v, a v ∈ v.adicCompletionIntegers F) ∧ y = D • coord i (x N) + N • a := by
    intro i
    refine (GlobalTheory.AdLat.integral_finiteAdele_complete_separated F).2 (fun N => D • coord i (x N))
      (fun N => hc _ (hx N) i) fun N k hN hk => ?_
    obtain ⟨w, hw, e⟩ := h N k hN hk
    exact ⟨_, hc w hw i, by rw [e, map_add, map_nsmul, smul_add, smul_comm D N]⟩
  choose y hy using key
  refine ⟨M * D, Nat.mul_pos hM hD, ∑ i, algebraMap (𝓞 E) E (o i) ⊗ₜ[F] y i, fun N hN => ?_⟩
  choose a ha hya using fun i => hy i N hN
  refine ⟨∑ i, algebraMap (𝓞 E) E (o i) ⊗ₜ[F] a i,
    sum_mem fun i _ => levelaf_tmul_mem _ (ha i), ?_⟩
  conv_rhs => rw [← sum_coord (x N)]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hya i, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ho,
    ← TensorProduct.smul_tmul', smul_smul, mul_comm D M]
end GlobalTheory.AdeleBaseChange
