-- Prove2me | solution 2 for MIPRE.LIDT.CL.chi_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:43.080054+00:00
-- url     : https://prove2.me/submissions/5fb80e54-0475-4afc-ae79-bc2faed24026

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame

open MIPRE
open MIPRE.LIDT
open MIPRE.LIDT.CL
open Finset MIPRE.LIDT
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d ldc : ℕ)
variable {F m}
omit [DecidableEq F]
theorem solution [NeZero m] (hm : m ∣ Fintype.card F) (s : F) :
    (chi hm s : ℕ) = (Fintype.equivFin F s).val / (Fintype.card F / m) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
