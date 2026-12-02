-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeTwistingSheafMap.pull_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:30.789513+00:00
-- url     : https://prove2.me/submissions/c70b6f0a-d009-4646-8ad4-aa8346ca7717

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_1b.hex_77.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_awayToSection_ratio
import Theorems.hex_ca.hex_20.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_chart_appLE
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.ConeTwistingSheafMap
theorem _root_.solution {V : Scheme.{0}} (j k : Fin (N + 1)) (x : V ⟶ Spec (CommRingCat.of (ChartR R N j)))
    (e : ⊤ ≤ (x ≫ chart R N j) ⁻¹ᵁ (GlobalTheory.ProjSpace.chart R N j ⊓ GlobalTheory.ProjSpace.chart R N k)) :
    ((pl (x ≫ chart R N j) e (GlobalTheory.ProjSpace.ratioUnit _ j k inf_le_left inf_le_right) : (Γ(V, ⊤))ˣ) : Γ(V, ⊤)) =
      x.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (ChartR R N j))).inv.hom (ratio R N j k)) := by
  have e0 : (⊤ : (Spec (CommRingCat.of (ChartR R N j))).Opens) ≤ chart R N j ⁻¹ᵁ GlobalTheory.ProjSpace.chart R N j := by
    have : (chart R N j).opensRange = GlobalTheory.ProjSpace.chart R N j := Proj.opensRange_awayι _ _ _ _
    rw [← this]
    exact fun y _ => ⟨y, rfl⟩
  rw [← chart_appLE j _ e0, awayToSection_ratio]
  have h1 : (GlobalTheory.ProjSpace.ratioUnit (GlobalTheory.ProjSpace.chart R N j ⊓ GlobalTheory.ProjSpace.chart R N k) j k inf_le_left inf_le_right :
      Γ(PSpace R N, GlobalTheory.ProjSpace.chart R N j ⊓ GlobalTheory.ProjSpace.chart R N k)) =
      ((PSpace R N).presheaf.map (homOfLE inf_le_left).op).hom (GlobalTheory.ProjSpace.ratio R N j k) := rfl
  change ((x ≫ chart R N j).appLE _ ⊤ e).hom _ = _
  rw [h1, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have h2 := Scheme.Hom.appLE_comp_appLE x (chart R N j) (GlobalTheory.ProjSpace.chart R N j) ⊤ ⊤ e0 le_top
  have h3 : x.appTop = x.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE ..
  rw [h3, ← CommRingCat.comp_apply, h2]
end GlobalTheory.CompanionTheory.ConeTwistingSheafMap
