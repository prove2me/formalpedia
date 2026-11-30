-- Prove2me | solution 1 for MIPRE.TM.CookLevin.Desc.decodeVar_state_iff
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T01:47:17.494778+00:00
-- url     : https://prove2.me/submissions/d238cc4e-d5e5-4b8e-bd45-c2e90a03fc82

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/Kinds.lean (solution of MIPRE.TM.CookLevin.Desc.decodeVar_state_iff);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.Language
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost
theorem qOfCode_qCode (q : Option Ctl) : qOfCode (qCode q) = some q := by
  unfold qOfCode qCode
  rw [dif_pos (show ((Fintype.equivFin (Option Ctl)) q : ℕ) < QC from
    (by unfold QC; exact (Fintype.equivFin (Option Ctl) q).isLt))]
  congr 1
  exact (Fintype.equivFin (Option Ctl)).symm_apply_apply q
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost
theorem qCode_lt (q : Option Ctl) : qCode q < QC := by
  unfold QC; exact (Fintype.equivFin (Option Ctl) q).isLt
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost
theorem qOfCode_eq_some {k : ℕ} {q : Option Ctl} (h : qOfCode k = some q) : qCode q = k := by
  unfold qOfCode at h
  split at h
  · cases h; simp [qCode]
  · cases h
end
end MIPRE.TM.CookLevin.Desc

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.TM.CookLevin.Desc
open SAT Cost Fml
variable (e G : ℕ)
theorem _root_.solution (F : Fields) (t : Fin (Sof e + 1)) (q : Option Interp.Ctl) :
    decodeVar e G F = some (.state t q) ↔ IsState e F ∧ F.t = t ∧ F.q = qCode q := by
  constructor
  · intro h
    unfold decodeVar at h
    split at h
    · rename_i hflag
      split at h
      · exfalso; split_ifs at h <;> (try split at h) <;> cases h
      · split at h
        · exfalso; split_ifs at h <;> (try split at h) <;> cases h
        · split at h
          · rename_i htag
            split at h
            · rename_i hb
              split at h
              · rename_i q' hq
                cases h
                have hq' := qOfCode_eq_some hq
                exact ⟨⟨hflag, htag, hb, by rw [← hq']; exact qCode_lt _⟩, rfl, hq'.symm⟩
              · cases h
            · cases h
          · exfalso; split_ifs at h <;> (try split at h) <;> cases h
    · exfalso; split_ifs at h <;> (try split at h) <;> cases h
  · rintro ⟨⟨hf, htag, hb1, hb2⟩, ht, hq⟩
    unfold decodeVar
    rw [if_pos hf, if_neg (by rw [htag]; decide), if_neg (by rw [htag]; decide), if_pos htag,
      dif_pos hb1, hq, qOfCode_qCode]
    simp only [Option.some.injEq]
    congr 1; ext; simp [ht]
end MIPRE.TM.CookLevin.Desc
