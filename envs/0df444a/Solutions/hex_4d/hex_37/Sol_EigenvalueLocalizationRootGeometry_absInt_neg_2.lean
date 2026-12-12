-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.absInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:04:10.140289+00:00
-- url     : https://prove2.me/submissions/f496fbfb-d6b4-4037-9399-8bffe72ac666

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Int) : absInt (-x) = absInt x := by
  simp only [absInt]; split <;> split <;> omega
