-- Prove2me | solution 1 for GlobalTheory.DatAtCheck.coord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:32:54.86648+00:00
-- url     : https://prove2.me/submissions/b61c69e8-1bbb-4ae3-8944-5d5877df456e

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_DatAtCheck_ker_mem_abLocus
import Theorems.hex_39.hex_99.Thm_GlobalTheory_DatAtCheck_isOpen_locus
import Theorems.hex_b2.hex_b1.Thm_GlobalTheory_PsiCoordLocal_not_mem_of_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DatAtCheck
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {p : ℕ} {C : SCF p} {P : PointsOfFlagModel.PtC Y C}
namespace GlobalTheory.DatAtCheck
theorem _root_.solution (A : DatAt Y P) (χ : A.Ylat) (r : A.R) (hr : PsiCoord A.U.D.toPre χ r) : fC A r ≠ 0 := by
  let q : Sp ↥C.S := (⊥ : PrimeSpectrum ↥C.S)
  have h := PsiCoordLocal.not_mem_of_coord (isOpen_locus A) (ker_mem_abLocus A q) (A.unitOn χ) hr
  intro h0
  apply h
  change fC A r ∈ (⊥ : Ideal ↥C.S)
  exact h0
end GlobalTheory.DatAtCheck
