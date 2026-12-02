-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.htY_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:15.362479+00:00
-- url     : https://prove2.me/submissions/07ba679d-c6e0-42a8-b017-747910865e0c

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_cd.hex_48.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_mk
import Theorems.hex_bb.hex_27.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_vecMul_ne
import Theorems.hex_3c.hex_14.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_ht_act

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
theorem _root_.solution (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (γ : GL (Fin 2) F) (y : D.Y) :
    D.HtY s ((γ : PG F) • y) = D.HtY (s ᵥ* γ.val) y := by
  obtain ⟨ω, z⟩ := y
  obtain ⟨x, rfl⟩ : ∃ x : Gf, (show D.Om from (x : Gf ⧸ D.H)) = ω := QuotientGroup.mk_surjective ω
  show D.HtY s (((D.j γ * x : Gf) : Gf ⧸ D.H), D.act γ z) = D.HtY (s ᵥ* γ.val) ((x : Gf ⧸ D.H), z)
  exact (htY_mk D hA s hs _ _).trans ((ht_act D hA s hs γ z x).trans (htY_mk D hA _ (vecMul_ne hs γ) z x).symm)
end UpperTheory.Esk.HeightsOnQuotientLemmas
