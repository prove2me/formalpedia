-- Prove2me | solution 1 for GlobalTheory.ChartCompare.law_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:36:35.084521+00:00
-- url     : https://prove2.me/submissions/abbbf039-8999-471b-b90e-9b8cfe282cee

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_e1.hex_db.Thm_GlobalTheory_ChartCompare_subst_jIn
import Theorems.hex_57.hex_7f.Thm_GlobalTheory_ChartCompare_famEquiv_apply
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_ChartCompare_jptG_eq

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
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
variable (j : JetPts t.G x0 d)
namespace GlobalTheory.ChartCompare
theorem _root_.solution (F : Fin d → Germ.PS S 2 d) :
    LawIs t.G x0 j F ↔ (∀ i, MvPowerSeries.constantCoeff (F i) = 0) ∧
      ∀ m, homAt x0 (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ famEquiv x0 t.G d j m =
        jptG t x0 d (famEquiv x0 t.G d j) m (0 : Fin 2) * jptG t x0 d (famEquiv x0 t.G d j) m (1 : Fin 2) := by
  refine and_congr_right fun _ => forall_congr' fun m => ?_
  rw [jptG_eq, jptG_eq, famEquiv_apply, hcomp, subst_jIn]
  exact eq_comm
end GlobalTheory.ChartCompare
