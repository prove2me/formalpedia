-- Prove2me | solution 3 for MarkovProcess.FiniteOrderedTimes.restrictPath_trans
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:04:07.062255+00:00
-- url     : https://prove2.me/submissions/27b01138-f75c-4d5a-84e9-26e3b85f608c

import Definitions.hex_bc.hex_58.Def_MarkovProcess_V3H_Time_FiniteOrderedTimes_717796dd
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Fin.Basic

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite ordered time families

This file provides increasing finite families of nonnegative times and the elementary operations
for restricting such families and their coordinate paths along order embeddings.  It is an
ordinary finite-dimensional API and makes no probability-law or stochastic-process claim.
-/

namespace MarkovProcess



namespace FiniteOrderedTimes









































end FiniteOrderedTimes

end MarkovProcess


open MarkovProcess
open MarkovProcess.FiniteOrderedTimes
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite ordered time families

This file provides increasing finite families of nonnegative times and the elementary operations
for restricting such families and their coordinate paths along order embeddings.  It is an
ordinary finite-dimensional API and makes no probability-law or stochastic-process claim.
-/



































open MarkovProcess.FiniteOrderedTimes in

@[simp]
theorem solution {k m n : ℕ} (e : Fin m ↪o Fin n) (d : Fin k ↪o Fin m)
    {α : Type*} (path : Fin n → α) :
    restrictPath d (restrictPath e path) = restrictPath (d.trans e) path := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold restrictPath; try unfold path; try unfold d.trans; first | rfl | omega | ring | norm_num | simp_all | grind)
