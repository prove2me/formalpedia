-- Prove2me | solution 3 for QEC.Coding.BDL26NativeTriangleColors.scan_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:10.531809+00:00
-- url     : https://prove2.me/submissions/89c6ef44-219b-4ce5-9319-b4ead7f105e1

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Definitions.hex_92.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleColors
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleColors
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26BoundedValence
open G
theorem solution {A : Type*} [DecidableEq A] (k : ℕ) (a : A) (i : Fin 3) :
    fiberScanQ k a i []=⟨0,1,0⟩ := by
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
  | (try unfold fiberScanQ; first | rfl | simp_all | ring | omega | grind | aesop)
