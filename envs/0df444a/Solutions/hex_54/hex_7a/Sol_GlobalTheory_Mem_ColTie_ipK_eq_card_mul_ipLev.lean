-- Prove2me | solution 1 for GlobalTheory.Mem.ColTie.ipK_eq_card_mul_ipLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:52.344918+00:00
-- url     : https://prove2.me/submissions/78570daa-1a60-46c8-b628-e464b7eeb5a1

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfBases
import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_Columns_RowFormsSum
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormClassSumPrincipalEqCardMulLevel
import Theorems.hex_96.hex_72.Thm_Formalism_L2_Col_levelSumX
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.R3 GlobalTheory.Mem.ColTie
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColTie
namespace GlobalTheory.Mem.ColTie
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
    (P : LevFam X.E X.K R.r Pr.vGs) (hX : X.Ok) (z z' : MtildeV W Ch sel mu P) :
    ipK W Ch sel mu P hX z z' = (Nat.card P.grp : X.K) * ipLev W Ch sel mu P hX z z' := by
  have h0 : (Nat.card P.grp : X.K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h1 := levelSumX W Ch sel mu P (mtildeOk W Ch sel mu hX P) (mtildeKOk W Ch sel mu hX) z.1 z'.1 z.2 z'.2
  unfold ipLev ipK
  rw [h1, mul_inv_cancel_left₀ h0]
end GlobalTheory.Mem.ColTie
