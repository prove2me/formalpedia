-- Prove2me | solution 1 for IspAudit.Section2.l1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:57:29.266191+00:00
-- url     : https://prove2.me/submissions/9345de39-6a8a-4147-890f-d7ddaddf2b75

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1

open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1)

-- Provenance: the audited artifact anthropics/formal-math, file Minimal/Blocks.lean,
-- at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).  The statement and
-- the proof body are the artifact's, transcribed verbatim; the changes are the
-- namespace, the prove2.me layout, and the re-proof of the helpers.
-- --
-- This file is the proof side of the card IspAudit.Section2.l1_nonneg: it imports no target, carries no
-- sorry, and every helper it uses is re-proved here.

namespace IspAudit.Section2.Sol_l1_nonneg

end IspAudit.Section2.Sol_l1_nonneg

theorem solution (p : ℂ[X]) : 0 ≤ l1 p :=   Finset.sum_nonneg fun _ _ => norm_nonneg _
