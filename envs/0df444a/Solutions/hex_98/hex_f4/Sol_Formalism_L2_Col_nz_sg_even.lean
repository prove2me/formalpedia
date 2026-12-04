-- Prove2me | solution 1 for Formalism.L2.Col.nz_sg_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:28.413675+00:00
-- url     : https://prove2.me/submissions/fcacac4d-176b-466a-a4f8-fceb07092cbc

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_96.hex_f3.Thm_Formalism_L2_Col_nz_sX_int
import Theorems.hex_0e.hex_80.Thm_Formalism_L2_Col_nz_sg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R}
namespace Formalism.L2.Col
theorem _root_.solution (hW : W.Ok) (hf : Even X.f) (he : ∀ j : Fin R.m, ∃ z : ℤ, ∑ τ, (W.row τ).e j = 2 * (z : ℚ))
    (a : Fin (R.N R.m - 1)) (ha : R.r ≤ a.1) : Even (∑ τ, (W.sgTrue τ).w (posX R a)) := by
  have hn' := rank_X'_eq R
  have hB : (a.1 - R.r) / R.t < R.m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; have := a.2; omega)
  obtain ⟨z, hz⟩ := he ⟨(a.1 - R.r) / R.t, hB⟩
  obtain ⟨y, hy⟩ := nz_sX_int R ((a.1 - R.r) / R.t)
  obtain ⟨c, hc⟩ := hf
  have h1 : ((∑ τ, (W.sgTrue τ).w (posX R a) : ℤ) : ℚ) = ((2 * (-z + (c : ℤ) * y) : ℤ) : ℚ) := by
    push_cast
    rw [Finset.sum_congr rfl fun τ _ => nz_sg_val hW τ a ha, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ]
    have h2 : ∑ τ, (W.row τ).eAt ((a.1 - R.r) / R.t) = 2 * (z : ℚ) := by
      rw [← hz]
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold RowPar.eAt
      rw [dif_pos hB]
    have h3 : Fintype.card X.Tau = c + c := hc
    rw [h2, h3, hy, nsmul_eq_mul]
    push_cast
    ring
  have h4 : ∑ τ, (W.sgTrue τ).w (posX R a) = 2 * (-z + (c : ℤ) * y) := by exact_mod_cast h1
  rw [h4]
  exact even_two_mul _
end Formalism.L2.Col
