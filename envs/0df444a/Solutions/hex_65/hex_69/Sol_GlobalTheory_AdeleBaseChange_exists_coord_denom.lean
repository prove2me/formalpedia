-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.exists_coord_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:05:55.598152+00:00
-- url     : https://prove2.me/submissions/edcb95ae-0612-4916-bb18-c10f8480df5b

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
import Theorems.hex_08.hex_da.Thm_GlobalTheory_AdeleBaseChange_algebraMap_int_mem
import Theorems.hex_9a.hex_f9.Thm_GlobalTheory_AdeleBaseChange_coord_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_30.Thm_Formalism_UG_P_levelaf_decomp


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
variable (F E)
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution : ∃ D : ℕ, 0 < D ∧ ∀ y ∈ RInt F E, ∀ i, D • coord i y ∈ intAd F := by
  classical
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
  obtain ⟨D, hD, h⟩ := exists_nat_mul_integral (Finset.univ.image
    fun p : Fin m × Fin (Module.finrank F E) =>
      (Module.finBasis F E).repr (algebraMap (𝓞 E) E (g p.1)) p.2)
  refine ⟨D, hD, fun y hy i => ?_⟩
  obtain ⟨r, hr, rfl⟩ := levelaf_decomp g hg hy
  rw [map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨o, ho⟩ := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  rw [coord_tmul, ← smul_assoc, ← ho, Algebra.smul_def]
  exact mul_mem (algebraMap_int_mem o) (hr j)
end GlobalTheory.AdeleBaseChange
