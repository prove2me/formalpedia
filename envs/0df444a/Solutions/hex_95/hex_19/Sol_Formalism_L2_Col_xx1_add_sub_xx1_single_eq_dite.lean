-- Prove2me | solution 1 for Formalism.L2.Col.xx1_add_sub_xx1_single_eq_dite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:00:56.429197+00:00
-- url     : https://prove2.me/submissions/fd3cf745-c8c8-4e41-8d33-3520abe183ec

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c : ℕ} (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (t δ : Loc.FC n' c' n c → E)
    (s : Fin (n' + c')) (l : Fin (n + c)) :
    Loc.xx1 xj (t + δ) (Pi.single s 1) l - Loc.xx1 xj t (Pi.single s 1) l =
      if hf : Loc.IsFree n' n c l.1 s.1 then δ ⟨(l, s), hf⟩ else 0 := by
  unfold Loc.xx1
  rw [← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin', Matrix.of_apply, ← LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_toLin', Matrix.of_apply]
  by_cases hf : Loc.IsFree n' n c l.1 s.1
  · rw [dif_pos hf, dif_pos hf, dif_pos hf, Pi.add_apply]
    ring
  · rw [dif_neg hf, dif_neg hf, dif_neg hf, sub_self]
end Formalism.L2.Col
