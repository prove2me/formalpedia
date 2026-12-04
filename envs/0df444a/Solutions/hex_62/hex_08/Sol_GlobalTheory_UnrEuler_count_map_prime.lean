-- Prove2me | solution 1 for GlobalTheory.UnrEuler.count_map_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:39.894653+00:00
-- url     : https://prove2.me/submissions/0fc35e00-9718-4d4a-a304-1deb1945d8a4

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_CMPrimeIdele_eq_of_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Classical
namespace GlobalTheory.UnrEuler
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)) :
    FractionalIdeal.count E w ((v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      if w.under (𝓞 F) = v then (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) else 0 := by
  classical
  have h0 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v.ne_bot
  rw [FractionalIdeal.count_coe E w h0]
  split_ifs with h
  · subst h
    have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
    rw [Ideal.count_associates_factors_eq h0 w.isPrime w.ne_bot,
      Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ _ h0]
  · rw [Nat.cast_eq_zero]
    by_contra hc
    rw [← Ne, Associates.count_ne_zero_iff_dvd h0 w.irreducible, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap] at hc
    apply h
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under (𝓞 F)).isPrime.ne_top hc).symm
end GlobalTheory.UnrEuler
