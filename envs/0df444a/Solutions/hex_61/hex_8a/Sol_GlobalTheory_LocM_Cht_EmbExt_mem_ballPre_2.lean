-- Prove2me | solution 2 for GlobalTheory.LocM.Cht.EmbExt.mem_ballPre
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:31:00.101124+00:00
-- url     : https://prove2.me/submissions/1d87ba80-3fe6-4aa0-96ac-d1fab27e6795

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt
theorem solution {Ω C : Type} [Field Ω] [NormedField C] [IsUltrametricDist C] (ι : Ω →+* C) (x : Ω) :
    x ∈ ballPre ι ↔ ‖ι x‖ ≤ 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ballPre; first | tauto | simp_all | grind | aesop)
