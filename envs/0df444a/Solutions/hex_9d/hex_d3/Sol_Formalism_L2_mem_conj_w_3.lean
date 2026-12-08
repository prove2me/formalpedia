-- Prove2me | solution 3 for Formalism.L2.mem_conj_w
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:59.06675+00:00
-- url     : https://prove2.me/submissions/53a899fa-f57f-4c1c-afce-6ebaff5578ff

import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
theorem solution (s : SplitPlace D.host.E) (x : 𝓞 D.host.E) : x ∈ (conjSplit s).w.asIdeal ↔ cO x ∈ s.w.asIdeal := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold conjSplit; try unfold w.asIdeal; try unfold s.w.asIdeal; first | tauto | simp_all | grind | aesop)
