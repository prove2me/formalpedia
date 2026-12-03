-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f0s1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:30.678574+00:00
-- url     : https://prove2.me/submissions/7110d240-6dc5-4aaf-bf89-a18d46ecbd7d

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
import Theorems.hex_42.hex_e2.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_pull_pull
import Theorems.hex_c6.hex_9f.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_pull_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
namespace LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
theorem _root_.solution {E : Spc} {U : Scheme.{0}} (x : Sx E 3 U) : (x.face 0).sub 1 1 (by omega) = x.sub 2 1 (by omega) := by
  unfold Sx.face Sx.sub SimplicialObject.δ
  rw [pull_pull]; exact pull_congr (by first | decide | (ext i; fin_cases i <;> rfl)) x
end LateralTheory.E.ChernCocycleFaceDegeneracyIdentities
