-- Prove2me | solution 1 for GlobalTheory.AdjRead.sum_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:25:12.465337+00:00
-- url     : https://prove2.me/submissions/ada7883c-d8c2-468c-853e-966113c20b8d

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_4a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBaseStatement
import Definitions.hex_9f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AbelianHolomorphicFrameReadingConstOfFormsCancelStatement
import Definitions.hex_7f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInvStatement
import Definitions.hex_9b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingPullbackPeriodRigidStatement
import Definitions.hex_3b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjReadingOne
import Theorems.hex_68.hex_31.Thm_GlobalTheory_AdjRead_psumL_apply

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdjRead
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
namespace GlobalTheory.AdjRead
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (p q : Fin 2 → Fin g → ℂ) :
    ∑ I : ULift.{0} (Finset (Fin 2)), ((cε 2 I : ℤ) : ℂ) * hermForm Hm (psumL 2 g I p) (psumL 2 g I q) =
      hermForm Hm (p 0) (q 1) + hermForm Hm (p 1) (q 0) := by
  have hadd1 : ∀ a b c : Fin g → ℂ, hermForm Hm (a + b) c = hermForm Hm a c + hermForm Hm b c := by
    intro a b c; simp [hermForm, add_dotProduct]
  have hadd2 : ∀ a b c : Fin g → ℂ, hermForm Hm a (b + c) = hermForm Hm a b + hermForm Hm a c := by
    intro a b c; simp [hermForm, star_add, Matrix.mulVec_add, dotProduct_add]
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [← Equiv.sum_comp Equiv.ulift.symm, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.ulift_symm_apply, psumL_apply, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), hadd1, hadd2, cε, Finset.card_empty, Finset.card_singleton,
    Finset.card_pair (show (0 : Fin 2) ≠ 1 by decide)]
  have hz1 : ∀ c : Fin g → ℂ, hermForm Hm 0 c = 0 := by intro c; simp [hermForm]
  simp only [hz1]
  push_cast
  ring
end GlobalTheory.AdjRead
