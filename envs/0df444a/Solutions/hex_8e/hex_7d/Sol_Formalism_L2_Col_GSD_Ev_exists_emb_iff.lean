-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.exists_emb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:35.227148+00:00
-- url     : https://prove2.me/submissions/a38ef69f-eb40-4d32-87cf-7c0b26237fd0

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Theorems.hex_a9.hex_01.Thm_Formalism_L2_Col_GSD_Ev_ev_injective
import Theorems.hex_d6.hex_8d.Thm_Formalism_L2_Col_GSD_Ev_tr_of_mem_Fi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (φ : S.Cl → E.Y → ℂ) :
    (∃ x, E.emb x = φ) ↔ φ ∈ E.Fi ∧ ∀ c, ∃ v : S.V, φ c = E.ev v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Submodule.subset_span ⟨x, rfl⟩, fun c => ⟨_, E.emb_apply x c⟩⟩
  · rintro ⟨hφ, hv⟩
    choose v hv using hv
    have hinv : v ∈ (S.toCSDOf h S.outSec).Forms := by
      intro c γ
      apply E.ev_injective
      show E.ev (S.ρ (γ : S.G) (v c)) = E.ev (v c)
      rw [← E.tr_ev, ← hv c]
      exact E.tr_of_mem_Fi hφ c γ γ.2
    refine ⟨(S.resOf h S.outSec).symm ⟨v, hinv⟩, ?_⟩
    funext c
    rw [E.emb_apply, hv c]
    congr 1
    exact congrFun (congrArg Subtype.val ((S.resOf h S.outSec).apply_symm_apply ⟨v, hinv⟩)) c
end Formalism.L2.Col.GSD.Ev
