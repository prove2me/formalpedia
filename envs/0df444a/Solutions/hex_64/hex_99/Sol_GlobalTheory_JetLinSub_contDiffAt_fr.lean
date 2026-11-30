-- Prove2me | solution 1 for GlobalTheory.JetLinSub.contDiffAt_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T04:39:19.159962+00:00
-- url     : https://prove2.me/submissions/8f64bf05-ac7f-4889-a014-cf9d945fd915

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_44.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnHolFamOfHolTo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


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
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetLinSub
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)
namespace GlobalTheory.JetLinSub
theorem _root_.solution {n : ℕ} (j : L.L.ι) (hj : (Φ.e 0).left PullbackSections.cpt ∈ L.L.U j) (a : ℤ)
    (Λ : (Fin n → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) :
    ContDiffAt ℂ ω (fun v : Fin (n * g) → ℂ => Φ.fr j (Λ (colsOf n g v)) ^ a) 0 := by
  have h0 := top_le_of_mem hj
  have h1 : AnalyticAt ℂ (Φ.fr j) 0 :=
    ReciprocityTheory.AnForm.Osgood.osgood g _ _ (Φ.hol (L.L.U j) 0).1 (Φ.fr_hol j) 0 h0
  have h2 : AnalyticAt ℂ (fun z => Φ.fr j z ^ a) 0 := h1.fun_zpow (Φ.fr_ne j 0 h0)
  let T : (Fin (n * g) → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap
    (Λ ∘ₗ { toFun := colsOf n g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  have h3 : AnalyticAt ℂ (fun z => Φ.fr j z ^ a) (T 0) := by rw [map_zero]; exact h2
  exact (h3.comp (T.analyticAt 0)).contDiffAt
end GlobalTheory.JetLinSub
