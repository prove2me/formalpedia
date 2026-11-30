-- Prove2me | solution 1 for GlobalTheory.LFun.Model.hasParam_trivial_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:33.368702+00:00
-- url     : https://prove2.me/submissions/41455aad-6362-436b-afab-2c9a7e5e6a0d

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
import Theorems.hex_e3.hex_45.Thm_GlobalTheory_LFun_Model_hasSatU_trivial
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Model
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {h : w.under (𝓞 F) = v}
namespace GlobalTheory.LFun.Model
theorem _root_.solution (hw : IsInertAt F E v w) {c : w.adicCompletion E →+* w.adicCompletion E}
    {ϖ : w.adicCompletion E} (hU : IsUnramInv ϖ c (qV F v)) {e : GLoc σ J v ≃* GU c n}
    (he : IsInertChart σ J L h c e) :
    HasParam σ J L h (Representation.trivial ℂ _ ℂ) (bcParam n (rhoU (qV_ne_zero v) n)) :=
  Or.inr ⟨hw, c, ϖ, e, _, hU, he, hasSatU_trivial hU _ n, rfl⟩
end GlobalTheory.LFun.Model
