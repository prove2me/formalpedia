-- Prove2me | solution 2 for GlobalTheory.UnrEuler.ConjVal.count_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:20.485043+00:00
-- url     : https://prove2.me/submissions/d6a55b8c-db1f-4cd8-a7ea-346030e49c4c

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverse
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ac.hex_28.Thm_GlobalTheory_UnrEuler_conjI_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrEuler.ConjVal
theorem _root_.solution {σ : E →ₐ[F] E} {c : E ≃+* E} (hc : ∀ x, σ x = c x) {v v' : HeightOneSpectrum (𝓞 E)}
    (h : ConjPl c v v') {J : Ideal (𝓞 E)} (hJ : J ≠ 0) :
    FractionalIdeal.count E v' (conjI σ (J : FractionalIdeal (𝓞 E)⁰ E)) =
      FractionalIdeal.count E v (J : FractionalIdeal (𝓞 E)⁰ E) := by
  classical
  have e : conjI σ (J : FractionalIdeal (𝓞 E)⁰ E) = (J.map (conjO σ) : Ideal (𝓞 E)) :=
    FractionalIdeal.extended_coeIdeal_eq_map _ _ _
  have hJ' : J.map (conjO σ) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.1 (e ▸ conjI_ne_zero σ (FractionalIdeal.coeIdeal_ne_zero.2 hJ))
  rw [e, FractionalIdeal.count_coe E _ hJ', FractionalIdeal.count_coe E _ hJ]
  congr 1
  have hm : Associates.mk J ≠ 0 := by rwa [ne_eq, Associates.mk_eq_zero]
  have hm' : Associates.mk (J.map (conjO σ)) ≠ 0 := by rwa [ne_eq, Associates.mk_eq_zero]
  have key : ∀ k : ℕ, k ≤ (Associates.mk v'.asIdeal).count (Associates.mk (J.map (conjO σ))).factors ↔
      k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
    intro k
    rw [← Associates.prime_pow_dvd_iff_le hm' v'.associates_irreducible,
      ← Associates.prime_pow_dvd_iff_le hm v.associates_irreducible,
      ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
      Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    have : (v'.asIdeal ^ k).comap (conjO σ) = v.asIdeal ^ k := by
      ext x
      rw [Ideal.mem_comap, ← HeightOneSpectrum.intValuation_le_pow_iff_mem,
        ← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := E),
        ← HeightOneSpectrum.valuation_of_algebraMap (K := E), ← h, ← hc]
      rfl
    rw [this]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)
end GlobalTheory.UnrEuler.ConjVal
