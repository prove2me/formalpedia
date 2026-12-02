-- Prove2me | solution 1 for KKP.bridgeGraph_spectral_excess
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:05:42.35506+00:00
-- url     : https://prove2.me/submissions/7cf1e152-91b0-4ea4-830c-797770f2d436

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_3a.hex_90.Thm_KKP_bridgeGraph_spectral_gap
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_65.hex_7d.Thm_CounterexampleCertificate_excess_numerator_pos


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) <
      BN.F ((bridgeGraph s).isHermitian_adjMatrix ℝ) := by
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hn := CounterexampleCertificate.excess_numerator_pos (s : ℝ) hr
  have hd := CounterexampleCertificate.denominator_pos (s : ℝ) hr
  have hpos : 0 < (656 * (s : ℝ) ^ 2 - 1366 * (s : ℝ) + 62) /
      (3 * (37 * (s : ℝ) - 1) ^ 2) := div_pos hn (by positivity)
  have hgap := bridgeGraph_spectral_gap s hs
  linarith
end KKP
