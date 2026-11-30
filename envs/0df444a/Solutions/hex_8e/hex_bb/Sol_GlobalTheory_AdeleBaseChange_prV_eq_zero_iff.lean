-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.prV_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T10:16:03.242371+00:00
-- url     : https://prove2.me/submissions/c2f0598f-56a3-46dc-a95b-9c25f54052b9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_9a.hex_38.Thm_GlobalTheory_AdeleBaseChange_map_eps_mul_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE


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
variable {ι : AfE F E →+* FiniteAdeleRing (𝓞 E) E}
  (hι : ∀ x a, ι (x ⊗ₜ[F] a) = algebraMap E _ x * adMap F E a)
include hι
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (z : AfE F E) :
    prV (E := E) v z = 0 ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) = v → ι z P = 0 := by
  constructor
  · intro h P hP
    subst hP
    have h1 := map_eps_mul_apply hι (P.under (𝓞 F)) z P
    rw [← afsplit_decomp, h, map_zero, map_zero, afsplitI_self, map_one, one_mul] at h1
    exact h1.symm
  · intro h
    have h1 : afsplitEps E v * z = 0 := by
      apply map_injective hι
      rw [map_zero]
      refine FiniteAdeleRing.ext _ fun P => ?_
      rw [map_eps_mul_apply hι]
      by_cases hP : P.under (𝓞 F) = v
      · rw [h P hP, mul_zero]; rfl
      · rw [afsplitI_ne v _ hP, map_zero, zero_mul]; rfl
    rw [← afsplit_prV_IE v (prV (E := E) v z), afsplit_decomp, h1, map_zero]
end GlobalTheory.AdeleBaseChange
