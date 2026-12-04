-- Prove2me | solution 1 for GlobalTheory.ArcInputCompare.eta_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:53.858267+00:00
-- url     : https://prove2.me/submissions/30fac7ac-5da4-4433-97f8-fc5e23d1f000

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TateUniformizationInput
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_MemOfPowEqInt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Theorems.hex_14.hex_30.Thm_GlobalTheory_ArcInputCompare_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcInputCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {R : Type} [CommRing R] [IsDomain R] {D : Datum H} {l : Level H} {P : DegPre R} [Module (𝓞 E) P.X]
  {oa : letI := H.starRing; P.OAct (𝓞 E)} {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Field F']
  [Algebra (FractionRing R) F'] (hB : P.TauBimult)
include hB
namespace GlobalTheory.ArcInputCompare
theorem _root_.solution (lv lv' : TateUniformizationInput.QLevel D l oa F)
    (h : ∀ v ∈ halfLat D l, QkPt.Equiv P F (lv.eta v) (lv'.eta v)) (v : D.La) :
    QkPt.Equiv P F (lv.eta v) (lv'.eta v) := by
  letI := H.starRing
  obtain ⟨m, hm, hm'⟩ := exists_split l
  have k : ∀ lv : TateUniformizationInput.QLevel D l oa F, QkPt.Equiv P F (lv.eta (m • v)) (lv.eta v) := fun lv => by
    have a := (add_iff_cls hB oa _ _ _).1 (lv.eta_add ((1 - m) • v) (m • v))
    rw [(zero_iff_cls hB oa _).1 ((lv.eta_ker _).2 (Submodule.smul_mem_smul hm' Submodule.mem_top)), zero_add,
      ← add_smul, sub_add_cancel, one_smul] at a
    exact (equiv_iff_cls hB oa _ _).2 a
  exact equiv_trans hB (equiv_symm hB (k lv))
    (equiv_trans hB (h _ (Submodule.smul_mem_smul hm Submodule.mem_top)) (k lv'))
end GlobalTheory.ArcInputCompare
