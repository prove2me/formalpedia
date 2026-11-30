-- Prove2me | solution 1 for CollatzEndpointTransport.Terras.card_residues_with_oddCount_ge_sub_le_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:57:44.324031+00:00
-- url     : https://prove2.me/submissions/a09f22c0-c1be-4d62-8ac3-9b3147a49ea5

import Definitions.hex_63.hex_30.Def_CollatzEndpointTransport_Common_TerrasParityBijection
import Definitions.hex_9d.hex_2d.Def_CollatzEndpointTransport_Common_TerrasBinomialTail
import Theorems.hex_eb.hex_0a.Thm_CollatzEndpointTransport_Terras_lowerBinomialSum_le_div
import Theorems.hex_1b.hex_4e.Thm_CollatzEndpointTransport_Terras_card_residues_with_oddCount_ge_sub

set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.Terras
open Nat Finset
namespace CollatzEndpointTransport.Terras
theorem _root_.solution
    {H K : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hKH : K ≤ H) :
    ((Finset.univ.filter
      (fun n : Fin (2 ^ H) => H - K ≤ oddCount H (n : ℕ))).card : ℝ) ≤
      (1 + x) ^ H / x ^ K := by
  rw [card_residues_with_oddCount_ge_sub H K hKH]
  exact lowerBinomialSum_le_div hx0 hx1 hKH
end CollatzEndpointTransport.Terras
