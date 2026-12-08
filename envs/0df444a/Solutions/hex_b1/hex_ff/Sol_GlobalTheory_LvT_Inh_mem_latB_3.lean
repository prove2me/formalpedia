-- Prove2me | solution 3 for GlobalTheory.LvT.Inh.mem_latB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:35.138829+00:00
-- url     : https://prove2.me/submissions/cfe2f35b-c7f2-462c-b19b-964bc1cd7a4f

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
theorem solution {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (B : HeightOneSpectrum (𝓞 K) → GL ι K) (x : ι → K) :
    x ∈ latB B ↔ ∀ Q a, ((((B Q)⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) a ∈ valO Q := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold valO; first | tauto | simp_all | grind | aesop)
