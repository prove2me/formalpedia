-- Prove2me | solution 1 for UnaryParityLifting.Exact.normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:44.21667+00:00
-- url     : https://prove2.me/submissions/f4381585-a8b2-4b6a-ac2d-a7b566a555fb

import Mathlib
import Definitions.hex_ab.hex_44.Def_UnaryParityLifting_Exact_certificateSyntax
import Theorems.hex_ec.hex_69.Thm_UnaryParityLifting_Exact_Aux_normalization_general

open UnaryParityLifting.Exact in
theorem solution (v S : ℕ) (H : LiftSAParity.CNF (Fin v))
    (hH : SourceCNF H) (enc : EncodingCharge (Fin v))
    (hcert : HasParityCertificate H enc S) :
    ∃ q : NormalizedCertificate H,
      q.Valid ∧ q.axiomMass ≤ S ∧ q.mass ≤ (v + 2) * S ∧ q.axiomSupport ≤ S := by
  have h := UnaryParityLifting.Exact.Aux.normalization_general S H hH enc hcert
  simpa only [Fintype.card_fin] using h
