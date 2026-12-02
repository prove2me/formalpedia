-- Prove2me | solution 1 for UpperTheory.V.PropA.aBound_of_descends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:07:28.062703+00:00
-- url     : https://prove2.me/submissions/ad4ca244-840b-4802-abee-5db8fe64b3b1

import Definitions.hex_69.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ExistsCentresLevel
import Definitions.hex_e7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_XUnip
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ShaLeV
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends
import Theorems.hex_fe.hex_10.Thm_UpperTheory_V_PropA_mem_levU_one
import Theorems.hex_3c.hex_e0.Thm_UpperTheory_V_PropA_Descends_eq_twLen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a1.hex_5e.Thm_UpperTheory_V_LDataCardLeFinrank_ptCase_of_isTotallyComplex
import Theorems.hex_0b.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaLen_eq_shaInv
import Theorems.hex_b0.hex_d2.Thm_UpperTheory_V_PropA_exists_centres_norm
import Theorems.hex_b0.hex_64.Thm_UpperTheory_V_PropA_lteNorm
import Theorems.hex_f9.hex_55.Thm_UpperTheory_V_PropA_shaLeV
import Theorems.hex_7a.hex_6e.Thm_UpperTheory_V_PropA_twLen_le_growth
import Theorems.hex_9b.hex_d7.Thm_UpperTheory_V_PropA_xUnip
import Theorems.hex_c9.hex_f3.Thm_UpperTheory_V_Tower_GenLE_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀]
variable {l L₀}
namespace UpperTheory.V.PropA
theorem _root_.solution (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK) {R c : ℕ}
    (ht : IsTower l L₀ R) {γ : G L₀ (AlgebraicClosure L₀)} (hu : IsLevel l (cycZ L₀ _ l γ : ℤ_[l]) c)
    (hc : ∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ c)) (h : Descends l L₀ γ) : Win.ABound l R L₀ := by
  have hX : GenBy l R (XP l L₀) := ht.gen
  have hγ := xUnip L₀ (AlgebraicClosure L₀) l l ⊤ isClosed_univ ht.gen.finite γ (mem_levU_one (lteNorm l _ c hu).2.1)
  refine ⟨?_, fun e he m L₁ _ _ _ h₁ L₂ _ _ _ h₂ Ω _ _ _ D => ?_⟩
  · obtain ⟨s, hs⟩ := exists_centres_norm hX hγ hu
    refine ⟨ℚ_[l], inferInstance, inferInstance, inferInstance, c, R, fun i => s i, le_rfl, hc,
      fun e he m L₁ _ _ _ h₁ B hB => ?_⟩
    rw [h.eq_twLen he h₁]
    refine hs e m B fun i => (hB i).trans (le_of_eq ?_)
    rw [PadicInt.norm_def]
    push_cast
    rfl
  · haveI := ht.complex
    haveI : IsTotallyComplex L₂ := isTotallyComplex_of_algebra L₀ L₂
    rw [h.eq_twLen he h₁]
    refine (twLen_le_growth hX hγ hu e m).trans (add_le_add ?_ le_rfl)
    rw [← h.eq_twLen he (m := jZero l R) h₂, ← shaLen_eq_shaInv D]
    exact shaLeV hP hF hT L₂ Ω l (ptCase_of_isTotallyComplex L₂ l) D e
end UpperTheory.V.PropA
