-- Prove2me | solution 1 for PositivityTheory.HtPt.Rg.isTorsPts_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:43.863316+00:00
-- url     : https://prove2.me/submissions/1242a55d-df3e-4305-86eb-180c7886fb82

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_d4.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RgProd
import Theorems.hex_76.hex_b8.Thm_P2M_PositivityTheory_HtPt_Rg_lift_mul__62f6a20def88

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rg
open scoped TensorProduct
variable {R : Type} [CommRing R] {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [GrpObj G']
variable {p : ℕ}
namespace PositivityTheory.HtPt.Rg
theorem _root_.solution {N N' : Type} [AddCommGroup N] [AddCommGroup N']
    {pt : N → (sp (R₀ := R) R ⟶ G)} {pt' : N' → (sp (R₀ := R) R ⟶ G')}
    (h : IsTorsPts G p pt) (h' : IsTorsPts G' p pt') :
    IsTorsPts (G ⊗ G') p (fun z : N × N' => lift (pt z.1) (pt' z.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, a'⟩ ⟨b, b'⟩ e
    have e1 := congrArg (· ≫ fst G G') e
    have e2 := congrArg (· ≫ snd G G') e
    simp only [lift_fst, lift_snd] at e1 e2
    exact Prod.ext (h.inj e1) (h'.inj e2)
  · rintro ⟨a, a'⟩ ⟨b, b'⟩
    simp only [Prod.fst_add, Prod.snd_add, h.add, h'.add]
    exact lift_mul' _ _ _ _
  · intro z
    rw [pow_eq_one_iff', h.range, h'.range]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨(a, b), ?_⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [ha, hb]
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨⟨a, by simp⟩, ⟨b, by simp⟩⟩
end PositivityTheory.HtPt.Rg
