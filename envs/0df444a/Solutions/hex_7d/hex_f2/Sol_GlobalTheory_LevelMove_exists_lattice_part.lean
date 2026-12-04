-- Prove2me | solution 1 for GlobalTheory.LevelMove.exists_lattice_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:38.086717+00:00
-- url     : https://prove2.me/submissions/a2175c4e-5c26-4cf9-8861-b0f60a055caf

import Mathlib
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_54.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsLatticePart
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_TorusExt_exists_qkPt
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LevelMove
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} (a : ArcIn D l (RingHom.id c.F) k bF)
namespace GlobalTheory.LevelMove
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (hB : D.TauBimult) (F : Type) [Field F]
    [IsAlgClosed F] [Algebra (FractionRing R) F] (n : ℕ) (hn : 0 < n) (y : D.X) : ∃ p : QkPt D F n, p.y = y :=
  exists_qkPt GlobalTheory.abelianSchemeLaws_all.1.mulN (Or.inr GlobalTheory.abelianSchemeLaws_all.1.polBaseChange) hB hn.ne' y
end GlobalTheory.LevelMove
