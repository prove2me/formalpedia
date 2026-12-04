-- Prove2me | solution 1 for GlobalTheory.RowTypeInv.entB_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:22:15.757781+00:00
-- url     : https://prove2.me/submissions/a75395b8-db85-4457-ac3d-a6d020d33f05

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Theorems.hex_4c.hex_77.Thm_GlobalTheory_RowTypeInv_fIdx_zero
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_RowTypeInv_scE_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [NumberField E] [StarRing E]
theorem solution (k₀ n : ℕ) (ex : ℕ → ℕ) (g : HomE E (n + 0) (n + 0)) (p p' : ℕ) (hp : p < n) (hp' : p' < n) :
    entB q k₀ 0 n 0 n ex ex g p p' = ent g p p' := by
  unfold entB ent
  rw [fIdx_zero, fIdx_zero, scE_lt n ex p hp, scE_lt n ex p' hp']
  simp
