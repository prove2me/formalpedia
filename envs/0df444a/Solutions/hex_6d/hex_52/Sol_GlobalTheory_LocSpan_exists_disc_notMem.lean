-- Prove2me | solution 1 for GlobalTheory.LocSpan.exists_disc_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T18:49:02.561701+00:00
-- url     : https://prove2.me/submissions/b3f9db42-bf8a-43cc-94e6-727ddd02e945

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_bd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIntegersLocalisationIffSumCmData
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.S.Loc ValuativeRel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LocSpan
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.LocSpan
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (p : HeightOneSpectrum (𝓞 F)) :
    ∃ (θ t : 𝓞 E) (d : 𝓞 F), (t : E) = star (θ : E) ∧ d ∉ p.asIdeal ∧
      algebraMap F E (d : F) = ((θ : E) - (t : E)) ^ 2 := by
  haveI := p.isMaximal
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) p.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))]
      exact bot_le)
  obtain ⟨θ, t, ht, hθ⟩ := hc.cmUnram.2.2 P hP
  have ht' : (t : E) = star (θ : E) := ht
  obtain ⟨d0, hd0⟩ := (hc.fixed (((θ : E) - (t : E)) ^ 2)).1 (by
    rw [ht', star_pow, star_sub, star_star]; ring)
  have hint : IsIntegral ℤ d0 := by
    have h1 : IsIntegral ℤ (algebraMap F E d0) := by
      rw [hd0]
      exact (θ.isIntegral_coe.sub t.isIntegral_coe).pow 2
    exact (isIntegral_algHom_iff ((algebraMap F E).toIntAlgHom) (algebraMap F E).injective).1 h1
  refine ⟨θ, t, ⟨d0, hint⟩, ht', ?_, hd0⟩
  intro hd
  rw [← hPp] at hd
  replace hd := Ideal.mem_comap.1 hd
  have : algebraMap (𝓞 F) (𝓞 E) ⟨d0, hint⟩ = (θ - t) ^ 2 := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_sub]
    exact hd0
  rw [this] at hd
  exact hθ (hP.isPrime.mem_of_pow_mem 2 hd)
end GlobalTheory.LocSpan
