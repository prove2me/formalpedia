-- Prove2me | solution 3 for Formalism.L2.Col.diagEmb_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:17.929025+00:00
-- url     : https://prove2.me/submissions/f89dd426-05b9-4f73-b5eb-13e16e0a1802

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_c1.hex_81.Def_Formalism_GL3MeanSquares_RankMulPowThreeHalvesLeFourthPower
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset IsDedekindDomain NumberField
open Formalism Formalism.L2 Formalism.L2.Col
variable {n : ℕ} {κ : Type} [CommRing κ]
variable {K : Type} [Field K]
theorem solution {r : ℕ} (h : r ≤ n) (g : GL (Fin r) κ) :
    (diagEmb κ h g : Matrix (Fin n) (Fin n) κ) = diagMat r n (g : Matrix (Fin r) (Fin r) κ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
