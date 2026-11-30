-- Prove2me | solution 1 for CrystallineSemistableComparison.D.cov_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:12:51.252793+00:00
-- url     : https://prove2.me/submissions/baa6b7d9-931d-418b-8006-1db56e27dd60

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_05.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SpanMap
import Definitions.hex_5c.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ColimLift
import Definitions.hex_9a.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TowerSeq
import Theorems.hex_43.hex_fb.Thm_CrystallineSemistableComparison_D_tower_seq
import Theorems.hex_4f.hex_83.Thm_CrystallineSemistableComparison_D_Leaf_colim_ex
import Theorems.hex_cf.hex_6a.Thm_CrystallineSemistableComparison_D_Leaf_colim_pf
import Theorems.hex_35.hex_d9.Thm_CrystallineSemistableComparison_D_Leaf_colim_test
import Theorems.hex_f5.hex_28.Thm_CrystallineSemistableComparison_D_Leaf_cov_cmp
import Theorems.hex_e9.hex_cf.Thm_CrystallineSemistableComparison_D_colim_lift
import Theorems.hex_25.hex_f0.Thm_GlobalTheory_CompanionTheory_colim_pf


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (r : ℕ → A), Pf p A → IsRt p r → ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Pf p B ∧ Cov p r B ∧ AIC B ∧ VAL (algebraMap A B (r 0)) ∧ Splits p (r 0) (algebraMap A B) := by
  intro p _ A _ r hA hr
  obtain ⟨G, _, _, f, h, h0⟩ := tower_seq p A r hA hr
  obtain ⟨L, _, _, ι, hι⟩ := Leaf.colim_ex A G f
  have hp := Leaf.colim_pf p A G f L ι hι
  have ht := Leaf.colim_test A (r 0) G f L ι hι (fun n => (h n).2.2.1) (fun n => (h n).2.2.2.1)
  refine ⟨L, inferInstance, inferInstance, hp.1 fun n => (h n).1, Leaf.cov_cmp p A L r fun m n a c hs => ?_, ht.1, ht.2, ?_⟩
  · obtain ⟨N, hN⟩ := hp.2 m n a c hs
    exact ⟨G N, inferInstance, inferInstance, (h N).2.1, hN⟩
  · intro T _ x hT h1 h2
    have step : ∀ n (y : {y : G n →+* T // y.comp (algebraMap A (G n)) = x}),
        ∃ y' : {y : G (n + 1) →+* T // y.comp (algebraMap A (G (n + 1))) = x}, ∀ z, y'.1 (f n z) = y.1 z := by
      intro n y
      obtain ⟨y', hy'⟩ := (h n).2.2.2.2 T y.1 hT h1 (by rw [← RingHom.comp_apply, y.2]; exact h2)
      have e : ∀ z, y' (f n z) = y.1 z := fun z => RingHom.congr_fun hy' z
      refine ⟨⟨y', RingHom.ext fun a => ?_⟩, e⟩
      rw [RingHom.comp_apply, ← (f n).commutes, e, ← RingHom.comp_apply, y.2]
    choose nx hnx using step
    let e0 := RingEquiv.ofBijective (algebraMap A (G 0)) h0
    let y : ∀ n, {y : G n →+* T // y.comp (algebraMap A (G n)) = x} := fun n =>
      Nat.rec ⟨x.comp e0.symm.toRingHom, RingHom.ext fun a => congrArg x (e0.symm_apply_apply a)⟩ (fun n t => nx n t) n
    obtain ⟨z, hz⟩ := colim_lift A G f L ι hι T (fun n => (y n).1) (fun n => hnx n (y n))
    refine ⟨z, RingHom.ext fun a => ?_⟩
    rw [RingHom.comp_apply, ← (ι 0).commutes, hz, ← RingHom.comp_apply, (y 0).2]
end CrystallineSemistableComparison.D
