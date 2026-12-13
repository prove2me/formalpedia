-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.regionExtension_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.524479+00:00
-- url     : https://prove2.me/submissions/1075663b-5e58-4e15-aa4f-fce9490c4cf6

import Mathlib
import Definitions.hex_81.hex_78.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Coordinates
import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph MultiscaleDecoder
open scoped Classical BigOperators
theorem solution {A : Type} [Fintype A] [DecidableEq A]
    (Y : Finset A) (w : Word BDL26Field (LocalRegionIndex Y)) (p : A) :
    extendWordLinear Y w p = extendLocalSignal Y w p := by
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
  | (try unfold extendWordLinear; try unfold extendLocalSignal; first | rfl | simp_all | ring | omega | grind | aesop)
