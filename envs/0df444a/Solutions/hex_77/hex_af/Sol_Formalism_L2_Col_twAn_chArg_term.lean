-- Prove2me | solution 1 for Formalism.L2.Col.twAn_chArg_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:00:56.501636+00:00
-- url     : https://prove2.me/submissions/28a44bf7-c3c5-4b4f-99f5-a4e9e9714537

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single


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
theorem _root_.solution {n' c' n c : ℕ} (x : (Fin (n' + c') → E) →ₗ[E] (Fin (n + c) → E)) (i : ℕ) :
    Loc.atN (x (Loc.eN E (n' + c') (n' + i + 1))) (n + i) =
      if h : n' + i + 1 < n' + c' ∧ n + i < n + c then x (Pi.single ⟨n' + i + 1, h.1⟩ 1) ⟨n + i, h.2⟩ else 0 := by
  by_cases h1 : n' + i + 1 < n' + c'
  · rw [basisVec_eq_single h1]
    unfold Loc.atN
    by_cases h2 : n + i < n + c
    · rw [dif_pos h2, dif_pos ⟨h1, h2⟩]
    · rw [dif_neg h2, dif_neg (fun h => h2 h.2)]
  · have e : Loc.eN E (n' + c') (n' + i + 1) = 0 := by
      funext l
      unfold Loc.eN
      rw [if_neg (by omega)]
      rfl
    rw [e, map_zero, dif_neg (fun h => h1 h.1)]
    unfold Loc.atN
    split_ifs <;> rfl
end Formalism.L2.Col
