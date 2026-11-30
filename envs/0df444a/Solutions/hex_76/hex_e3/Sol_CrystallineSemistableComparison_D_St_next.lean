-- Prove2me | solution 1 for CrystallineSemistableComparison.D.St.next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:07:25.999424+00:00
-- url     : https://prove2.me/submissions/eec255d8-80e0-441c-b518-32d241e02ad6

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_05.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SpanMap
import Definitions.hex_5c.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ColimLift
import Definitions.hex_9a.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TowerSeq
import Theorems.hex_35.hex_3d.Thm_CrystallineSemistableComparison_D_Leaf_cov_comp
import Theorems.hex_87.hex_0b.Thm_CrystallineSemistableComparison_D_cov_step
import Theorems.hex_1a.hex_5d.Thm_GlobalTheory_CompanionTheory_CovComp_cov_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
attribute [instance] St.ring St.alg
namespace CrystallineSemistableComparison.D
namespace St
theorem _root_.solution (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] {r : ℕ → A} (hA : Pf p A) (hr : IsRt p r) (s : St p r) :
    ∃ (s' : St p r) (f : s.G →ₐ[A] s'.G), AICm (f : s.G →+* s'.G) ∧ VALm (algebraMap A s.G (r 0)) (f : s.G →+* s'.G) ∧
      Splits p (algebraMap A s.G (r 0)) (f : s.G →+* s'.G) := by
  obtain ⟨B, _, _, hB, hc, h1, h2, h3⟩ := cov_step p s.G (fun k => algebraMap A s.G (r k)) s.pf
    (fun k => by rw [← map_pow, hr k])
  letI : Algebra A B := ((algebraMap s.G B).comp (algebraMap A s.G)).toAlgebra
  haveI : IsScalarTower A s.G B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨⟨B, hB, Leaf.cov_comp p A s.G B r hA s.pf hr s.cov hc⟩, IsScalarTower.toAlgHom A s.G B, h1, h2, h3⟩
end St
end CrystallineSemistableComparison.D
