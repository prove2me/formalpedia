-- Prove2me | solution 3 for Formalism.NG.gen_relMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:02.598524+00:00
-- url     : https://prove2.me/submissions/d72630ae-594a-444b-a4ae-f3fdd1a42832

import Definitions.hex_30.hex_42.Def_Formalism_CharacterColumnKernels_StatementG
import Definitions.hex_e2.hex_8a.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GenRelMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.NG
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem solution {a b : Type*} [Fintype a] [Fintype b] (X : Matrix a b O) (v : b → KO O) (i : a) :
    relMap O (KO O) X v i = ∑ j, X i j • v j := by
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
  | (try unfold relMap; first | rfl | simp_all | ring | omega | grind | aesop)
