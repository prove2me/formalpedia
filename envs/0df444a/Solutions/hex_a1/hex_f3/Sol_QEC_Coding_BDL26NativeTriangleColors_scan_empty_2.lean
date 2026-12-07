-- Prove2me | solution 2 for QEC.Coding.BDL26NativeTriangleColors.scan_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:18.961338+00:00
-- url     : https://prove2.me/submissions/658949b8-b665-4d57-a9af-9c7a902972cf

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
