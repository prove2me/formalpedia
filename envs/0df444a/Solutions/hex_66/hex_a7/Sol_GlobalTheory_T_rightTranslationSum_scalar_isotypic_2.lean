-- Prove2me | solution 2 for GlobalTheory.T.rightTranslationSum_scalar_isotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:31:13.537755+00:00
-- url     : https://prove2.me/submissions/f56e35a6-8ab3-48b0-bb12-e3d9a308144a

import Mathlib
import Definitions.hex_1e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RightTranslationSumScalarIsotypic
import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RightTranslationSumScalarIsotypicStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6c.hex_51.Thm_GlobalTheory_SumTransIso_sumRt_isoTyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : Formalism.L2.NG.AlgWt L n) (S : Submodule ℂ (Formalism.AUTREP.GAf L n → a.W)), Formalism.L2.NG.IsIrrRep a.ρ S → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (ι : Type) (R : Finset ι) (r : ι → Formalism.AUTREP.GAf L n) (c : ℂ), (∀ f ∈ S, (∀ κ ∈ Umax L n, TrivOutside {v} κ → Formalism.L2.NG.rt L n κ f = f) → ∑ γ ∈ R, Formalism.L2.NG.rt L n (r γ) f = c • f) → ∀ f ∈ Formalism.L2.NG.isoTyp a.ρ S, (∀ κ ∈ Umax L n, TrivOutside {v} κ → Formalism.L2.NG.rt L n κ f = f) → ∑ γ ∈ R, Formalism.L2.NG.rt L n (r γ) f = c • f := by
  first | exact @GlobalTheory.SumTransIso.sumRt_isoTyp | exact GlobalTheory.SumTransIso.sumRt_isoTyp | (intros; apply GlobalTheory.SumTransIso.sumRt_isoTyp <;> assumption)
end _root_.GlobalTheory.T
