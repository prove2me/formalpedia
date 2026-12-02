-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.lamF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:38.282794+00:00
-- url     : https://prove2.me/submissions/2eab1bd9-14c2-4097-af86-dcc079d6ac20

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_bb.hex_27.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_vecMul_ne
import Theorems.hex_b9.hex_c2.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_smul
import Theorems.hex_e9.hex_56.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fix_mk
import Theorems.hex_ad.hex_b1.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fix_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (T : ℝ) (γ δ : PG F) (y : D.Y) (h : y ∈ D.LamF T γ) :
    δ • y ∈ D.LamF T (δ * γ * δ⁻¹) := by
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  simp only [Dat.LamF, Set.mem_ofPred_eq] at h ⊢
  intro s hs hf
  rw [htY_smul D hA s hs d y]
  exact h _ (vecMul_ne hs d) ((fix_mk _ g).2 ((fix_conj s g d).1 hf))
end UpperTheory.Esk.HeightsOnQuotientLemmas
