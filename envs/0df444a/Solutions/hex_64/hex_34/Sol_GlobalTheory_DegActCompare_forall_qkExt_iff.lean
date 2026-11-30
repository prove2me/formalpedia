-- Prove2me | solution 1 for GlobalTheory.DegActCompare.forall_qkExt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:59:20.479988+00:00
-- url     : https://prove2.me/submissions/69425815-a846-4509-aa91-bca06f7b8d07

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_9d.hex_73.Thm_GlobalTheory_DegActCompare_qkMap_iff_exists
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_DegActCompare_qkExt_unique
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt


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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Field F']
  [Algebra (FractionRing R) F'] {k : ℕ}
namespace GlobalTheory.DegActCompare
theorem _root_.solution (hB : D.TauBimult) (σ : F →ₐ[FractionRing R] F') (p : QkPt D F k) (p' : QkPt D F' k) :
    (∀ q, QkExt (σ : F →+* F') p q → QkPt.Equiv D F' q p') ↔ TorusGraphMaps.QkMap σ p p' := by
  rw [qkMap_iff_exists]
  constructor
  · intro h
    obtain ⟨q, hq, -⟩ := TorusExt.existsUnique_qkExt hB (σ : F →+* F') (RingHom.ext σ.commutes) p
    exact ⟨q, hq, h q hq⟩
  · rintro ⟨q, hq, e⟩ q' hq'
    rwa [qkExt_unique hq' hq]
end GlobalTheory.DegActCompare
