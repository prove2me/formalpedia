-- Prove2me | solution 2 for GlobalTheory.TwistChoice.valuesIn_of_psiOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:12.572294+00:00
-- url     : https://prove2.me/submissions/22a73e97-8306-4adc-80be-5a9861aa1563

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_8b.hex_ef.Thm_GlobalTheory_TwistChoice_pow_eq_one_of_mem_zpowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {p : TwPack D} {B : Finset (PlE D.host)} (h : BlochKatoReduction.Gen.PsiOk p.1 B p.2.1 p.2.2.1 p.2.2.2)
    (hz : ∃ z : D.what₂.LL, IsPrimitiveRoot z (D.ntw.l p.1 ^ p.2.2.1)) : ValuesIn p := by
  obtain ⟨i, Q, k, ψ⟩ := p
  obtain ⟨-, -, -, -, -, h1, -⟩ := h
  refine ⟨D.ntw.l i ^ k, pow_pos (D.ntw.lPrime i).out.pos _, hz, fun δ => ?_⟩
  obtain ⟨g, hg⟩ := D.ntw.art_surj i Q δ
  have h2 : ψ δ ∈ Subgroup.zpowers (D.ntw.zk i k) := by
    rw [← hg]
    exact h1 g
  exact pow_eq_one_of_mem_zpowers (D.ntw.zk_prim i k) h2
end GlobalTheory.TwistChoice
