-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_prefix_encodeComposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:48:16.679609+00:00
-- url     : https://prove2.me/submissions/e7f1412d-150e-448b-a9cb-5850e5c7cbd6

import Definitions.hex_28.hex_27.Def_CollatzEndpointTransport_Common_TerrasIntegerAffine
import Definitions.hex_13.hex_b0.Def_CollatzEndpointTransport_Linear_FixedTotalComposition
import Mathlib.Data.List.OfFn
import Definitions.hex_dc.hex_70.Def_CollatzEndpointTransport_Linear_FixedTotalWordCorrection
import Theorems.hex_2c.hex_a1.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_nil
import Theorems.hex_cc.hex_e8.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_replicate_false_append
import Theorems.hex_29.hex_c0.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_nil
import Theorems.hex_05.hex_2d.Thm_CollatzEndpointTransport_FixedTotal_encodeBlocks_cons
import Theorems.hex_10.hex_8c.Thm_CollatzEndpointTransport_FixedTotal_wordCorrectionFrom_zero_encodeBlocks
import Theorems.hex_a4.hex_f3.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_cons
import Theorems.hex_e4.hex_d7.Thm_CollatzEndpointTransport_FixedTotal_syracuseNumeratorList_nil
import Theorems.hex_46.hex_8d.Thm_CollatzEndpointTransport_Terras_integerCorrection_zero
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_cons
attribute [local simp] CollatzEndpointTransport.FixedTotal.syracuseNumeratorList_nil
attribute [local simp] CollatzEndpointTransport.Terras.integerCorrection_zero


attribute [local simp] CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_nil
attribute [local simp] CollatzEndpointTransport.FixedTotal.encodeBlocks_cons

set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {N : ℕ} (u : ℕ) (c : Composition N) :
    wordCorrectionFrom 0 0
        (List.replicate u false ++ encodeBlocks c.blocks) =
      2 ^ u * syracuseNumerator c := by
  rw [wordCorrectionFrom_replicate_false_append]
  simpa [syracuseNumerator] using
    wordCorrectionFrom_zero_encodeBlocks u c.blocks
      (fun k hk => c.blocks_pos hk)
end CollatzEndpointTransport.FixedTotal
