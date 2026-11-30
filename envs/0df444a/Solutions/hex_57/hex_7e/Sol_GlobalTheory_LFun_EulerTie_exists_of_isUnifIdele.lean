-- Prove2me | solution 1 for GlobalTheory.LFun.EulerTie.exists_of_isUnifIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:23.746546+00:00
-- url     : https://prove2.me/submissions/a7d23575-87f8-4a66-8326-9da91f0d249b

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_fb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationOfMemNotMemSq
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_LFun_EulerTie_comp_finComp
import Theorems.hex_30.hex_74.Thm_GlobalTheory_LFun_EulerTie_glue_eq_locIdele
import Theorems.hex_2f.hex_1c.Thm_GlobalTheory_LFun_EulerTie_isDelta_of_isPrimeIdem
import Theorems.hex_fa.hex_43.Thm_GlobalTheory_LFun_EulerTie_valuation_of_mem_notMem_sq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.LFun.EulerTie
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.LFun.EulerTie
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {x : (AE F E)ˣ} (h : IsUnifIdele σ P x) :
    ∃ u, Formalism.L2.Host.IsUnifAt P u ∧ x = locIdele F P u := by
  obtain ⟨e, f, ϖ, he, h1, h2, hx⟩ := h
  have hv : Valued.v (algebraMap E (P.adicCompletion E) (ϖ : E)) = WithZero.exp (-1 : ℤ) :=
    (Formalism.UG.P.levelaf_valued_algebraMap _ _).trans (valuation_of_mem_notMem_sq P h1 h2)
  have h0 : algebraMap E (P.adicCompletion E) (ϖ : E) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine ⟨Units.mk0 _ h0, hv, Units.ext (hx.trans (glue_eq_locIdele (isDelta_of_isPrimeIdem he) ?_))⟩
  rw [comp_finComp.2.2.1]
  rfl
end GlobalTheory.LFun.EulerTie
