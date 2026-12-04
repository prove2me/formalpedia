-- Prove2me | solution 1 for Formalism.L2.Col.lamXmsym_eq_lamSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:09.486485+00:00
-- url     : https://prove2.me/submissions/9890d0c6-9e77-4bb4-ae45-f6ea4a3935f6

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_c1.hex_cb.Thm_Formalism_L2_Col_lamJsym_eq_lamSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (e : κ ≃+* k') (σ₀ : K →+* ℂ) (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k rS t m : ℕ} (ht : 0 < t)
    (hn : k + 2 * rS + 1 + m * t ≤ n) (h : k + 2 * rS + 1 ≤ n) (M : ↥(HXmsym κ n k (k + 2 * rS + 1) t m rS h)) :
    σ₀ ((lamXmsym ψ χ n k (k + 2 * rS + 1) t m rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamSym (glmPsi e σ₀ ψ) (fun s => glmChi e σ₀ (χ s)) k rS t m ((M.1 : Matrix (Fin n) (Fin n) κ).map e) :=
  lamJsym_eq_lamSym e σ₀ ψ χ ht hn h ⟨M.1, M.2.1⟩
end Formalism.L2.Col
