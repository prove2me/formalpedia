-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Cons.kaBig_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:42.860832+00:00
-- url     : https://prove2.me/submissions/7df2d5b9-6cdd-48c6-a58c-9b525f698a7a

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_6a.hex_9c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_LiftErrorLocal
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Cons
theorem _root_.solution (D : D7) (hK : DV.KapDef D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau)
    (i : Fin (D.R.sigW j).1) : 0 ≤ D.what₂.kaBig j τ i := by
  have hk : D.R.m + 3 ≤ D.R.k := D.R.m_add_three_le_k
  have hs : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have hi := i.2
  have hlt : D.R.k + j - 2 < (D.R.sigW j).1 := by omega
  have h3 := kaBig_anti D hK h1 h2 τ
    (show i ≤ (⟨D.R.k + j - 2, hlt⟩ : Fin (D.R.sigW j).1) from
      Fin.le_def.2 (by show i.1 ≤ D.R.k + j - 2; omega))
  have hq := (hK j h1 h2 τ).1 ⟨D.R.k + j - 2, hlt⟩
  suffices hsuf : (0 : ℚ) ≤ D.what₂.kaBig j τ ⟨D.R.k + j - 2, hlt⟩ by
    have h4 : (0 : ℤ) ≤ D.what₂.kaBig j τ ⟨D.R.k + j - 2, hlt⟩ := by exact_mod_cast hsuf
    exact le_trans h4 h3
  rw [hq]
  show (0 : ℚ) ≤ DV.aPlusQ D j τ (D.R.k + j - 2)
  have hm1 : j - 1 < D.R.m := by omega
  have g := (D.hc τ).gap_be ⟨j - 1, hm1⟩
  have hsig : DV.sigPar D τ (D.R.k + j - 2) = -(D.hc τ).b ⟨j - 1, hm1⟩ := by
    unfold DV.sigPar
    have c1 : ¬ (D.R.k + j - 2 < D.R.k - 1) := by omega
    have c2 : D.R.k + j - 2 - (D.R.k - 1) < D.R.m := by omega
    rw [dif_neg c1, dif_pos c2]
    have e : (⟨D.R.k + j - 2 - (D.R.k - 1), c2⟩ : Fin D.R.m) = ⟨j - 1, hm1⟩ :=
      Fin.ext (by show D.R.k + j - 2 - (D.R.k - 1) = j - 1; omega)
    rw [e]
  have he : DV.eQ D j τ = (D.hc τ).e ⟨j - 1, hm1⟩ := by
    unfold DV.eQ
    rw [dif_pos ⟨h1, h2⟩]
  have e1 : ((D.R.k + j - 2 : ℕ) : ℚ) = (D.R.k : ℚ) + j - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have e2 : (D.R.nV : ℚ) = (D.R.k : ℚ) + D.R.m - 1 + D.R.t := by
    show ((D.R.k + D.R.m - 1 + D.R.t : ℕ) : ℚ) = _
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold DV.aPlusQ
  rw [hsig, he, e1, e2]
  linarith
end Formalism.MainNotions.DIV.Cons
