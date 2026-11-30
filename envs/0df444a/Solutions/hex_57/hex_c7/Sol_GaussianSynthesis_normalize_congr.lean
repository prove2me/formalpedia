-- Prove2me | solution 1 for GaussianSynthesis.normalize_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.497676+00:00
-- url     : https://prove2.me/submissions/abc0c7c5-69d3-4b38-b426-7c072e035e35

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Theorems.hex_16.hex_df.Thm_GaussianSynthesis_normalize_sound
import Theorems.hex_0c.hex_2f.Thm_GaussianSynthesis_normalize_canonical
import Theorems.hex_90.hex_ae.Thm_GaussianSynthesis_canonical_unique
import Theorems.hex_1a.hex_c6.Thm_GaussianParity_SameValue_symm
import Theorems.hex_fc.hex_7e.Thm_GaussianParity_SameValue_trans


set_option autoImplicit true
open GaussianSynthesis
open GaussianParity
namespace GaussianSynthesis
theorem _root_.solution {x y : Fraction} (h : SameValue x y) :
    normalize x = normalize y := by
  apply canonical_unique (normalize_canonical x) (normalize_canonical y)
  exact SameValue.trans (normalize_sound x)
    (SameValue.trans h (SameValue.symm (normalize_sound y)))
end GaussianSynthesis
