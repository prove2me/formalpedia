-- Prove2me | solution 1 for GlobalTheory.ClsVal.Cmp.isCover_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:18.885389+00:00
-- url     : https://prove2.me/submissions/3167e0de-4074-42bf-8363-37ce7b812986

import Mathlib
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_ReadingWithSpecialisation
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal GlobalTheory.IndefiniteRowSideFullHecke.ReadingWithSpecialisation
open scoped Classical
open GlobalTheory GlobalTheory.ClsVal GlobalTheory.ClsVal.Cmp
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ClsVal.Cmp
theorem _root_.solution (d : DeltaDat Xo c n) (hA : l.A = 1) (hA₂ : d.l₂.A = 1) :
    IsCover d ↔ d.IsLev ∧ (Dw.p = Dw.q → OverBase d) ∧ ∃ _ : StarRing (𝓞 E), IsNab d.Xo₂ d.c₂ d.nab₂ := by
  have hle : KA l ≤ KA d.l₂ := by
    show IntermediateField.adjoin ℚ {H.rt0, zeta l.A} ≤ IntermediateField.adjoin ℚ {H.rt0, zeta d.l₂.A}
    rw [hA, hA₂]
  constructor
  · rintro ⟨hl, -, ⟨j, hj, hjr⟩, hnab⟩
    refine ⟨hl, fun _ h => ?_, hnab⟩
    rw [eq_incl h j hj] at hjr
    exact hjr
  · rintro ⟨hl, hob, hnab⟩
    refine ⟨hl, by rw [hA]; exact Nat.coprime_one_right _,
      ⟨(IntermediateField.inclusion hle).toRingHom, coe_incl hle, ?_⟩, hnab⟩
    by_cases hpq : Dw.p = Dw.q
    · exact hob hpq hle
    · exact overBase_of_ne hpq hA d hle
end GlobalTheory.ClsVal.Cmp
