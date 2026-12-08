-- Prove2me | solution 3 for GlobalTheory.Mem.Base.fields_emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:28.385488+00:00
-- url     : https://prove2.me/submissions/a78db8bb-6537-407a-bd38-9b540ef3440c

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
open GlobalTheory.Mem.Base
variable (B : Base)
theorem solution (τ : Tau B.R) (x : B.host.E) :
    B.fields.emb τ x = B.embE (B.host.sigmaOf (τ : B.R.GG) x) := by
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
  | (try unfold B.R.GG; first | rfl | simp_all | ring | omega | grind | aesop)
