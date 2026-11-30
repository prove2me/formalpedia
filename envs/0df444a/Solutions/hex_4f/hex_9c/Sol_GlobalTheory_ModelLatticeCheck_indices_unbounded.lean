-- Prove2me | solution 1 for GlobalTheory.ModelLatticeCheck.indices_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:18:30.479665+00:00
-- url     : https://prove2.me/submissions/962a4fa6-90d0-478d-b651-89efe30919c4

import Mathlib
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_DataXOfModel
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ModelLatticeCheck
namespace GlobalTheory.ModelLatticeCheck
theorem _root_.solution {D : D7} (T : Core D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (k : (T.U j σ).Comp)
    (X : DataX D.host.E D.R.r) (hX : Fits T j σ k X) (B : ℕ) :
    ∃ Y : DataX D.host.E D.R.r, Fits T j σ k Y ∧ B < Y.NA ∧ B < Y.NC := by
  refine ⟨{ X with
    NA := (B + 1) * X.NA
    NC := (B + 1) * X.NC
    NA_pos := Nat.mul_pos (by omega) X.NA_pos
    NC_pos := Nat.mul_pos (by omega) X.NC_pos
    NA_sub := fun x hx => ?_
    NC_sub := fun x hx => ?_ }, hX, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (X.NA_sub x hx) _
  · rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (X.NC_sub x hx) _
  · have := X.NA_pos
    show B < (B + 1) * X.NA
    nlinarith
  · have := X.NC_pos
    show B < (B + 1) * X.NC
    nlinarith
end GlobalTheory.ModelLatticeCheck
