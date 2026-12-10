-- Prove2me | solution 1 for GlobalTheory.T.exists_family_uniformisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:21.158674+00:00
-- url     : https://prove2.me/submissions/b8ab829a-b723-495b-9312-0c6e6fc8bf7b

import Mathlib
import Definitions.hex_26.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyUniformisation
import Mathlib
import Definitions.hex_61.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDetRule
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_bb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyUniformisationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_04.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Rec_PeriodComp_comp_iff_period
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Rec.FlatTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Z : Comp Xo c) (r : ℕ) (U : Unf Xo c c.F.val.toRingHom r), 1 ≤ r → IsUnf U → (∀ b : Om Z, IsAlgebraic c.F b → b ∈ (algebraMap c.F (Om Z)).range) → ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n), IsTypeFn H D.p D.q ty ∧ ∀ y : Sp ℂ ⟶ Xo.XF c, y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → (Set.range y ⊆ (Z : Set (Xo.XF c)) ↔ ∃ P, IsPeriod (FU.Di i) ty P ∧ under y = FU.u i P) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Rec.PeriodComp.comp_iff_period | exact GlobalTheory.CompanionTheory.Ar.Rec.PeriodComp.comp_iff_period | (intros; apply GlobalTheory.CompanionTheory.Ar.Rec.PeriodComp.comp_iff_period <;> assumption)
end _root_.GlobalTheory.T
