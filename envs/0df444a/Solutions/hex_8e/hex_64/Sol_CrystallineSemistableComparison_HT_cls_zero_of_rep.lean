-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.cls_zero_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:46:03.130369+00:00
-- url     : https://prove2.me/submissions/6633ecef-ca85-4945-bbd6-c69f3577933e

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {a b : IdF A} (hb : ∀ T, b.S T = ⊥) {n : ℕ} (z : CH.Cn (CH.modF A) n) (hz : CH.d _ n z = 0)
    (h : Rep a b z 0) : (CH.cx (CH.modF A)).cls z hz = 0 := by
  obtain ⟨f, hf, e, hv⟩ := h
  have inj : ∀ (T : C) (x y : A.obj T), Ideal.Quotient.mk (b.S T) x = Ideal.Quotient.mk (b.S T) y → x = y := fun T x y hxy => by
    have := Ideal.Quotient.eq.1 hxy
    rwa [hb, Ideal.mem_bot, sub_eq_zero] at this
  have hB := ((CrystallineSemistableComparison.P.cls_surj (CH.cx (sq a b)) n).2.1 f hf).1 e.symm
  refine ((CrystallineSemistableComparison.P.cls_surj (CH.cx (CH.modF A)) n).2.1 z hz).2 ?_
  cases n with
  | zero =>
    have h0 : f = 0 := hB
    change z = 0
    funext s
    refine inj _ _ _ ((hv s).symm.trans ?_)
    rw [h0]; rfl
  | succ n =>
    obtain ⟨g, hg⟩ := hB
    let g' : CH.Cn (CH.modF A) n := fun s => out a b (g s)
    let m₁ := toSq (IdF.top A) b fun _ => rfl
    let m₂ : CH.Mor (sq a b) (sq (IdF.top A) b) (RingHom.id R) := sqLe (fun _ => le_top) fun _ => le_rfl
    have e1 : m₁.pullC n g' = m₂.pullC n g := by
      funext s
      refine Subtype.ext ?_
      have := mk_out a b (g s)
      change Ideal.Quotient.mk _ (out a b (g s)) = Ideal.Quotient.factorₐ R le_rfl (show sqM a b _ from g s).1
      conv_rhs => rw [← this]
      rfl
    have e2 : m₁.pullC (n + 1) (CH.d _ n g') = m₂.pullC (n + 1) f := by
      rw [← m₁.d_pullC, e1, m₂.d_pullC]
      exact congrArg _ hg
    refine ⟨g', funext fun s => inj _ _ _ ?_⟩
    have e3 := congrArg Subtype.val (congrFun e2 s)
    refine e3.trans ?_
    change Ideal.Quotient.factorₐ R le_rfl (show sqM a b _ from f s).1 = _
    rw [hv s]; rfl
end CrystallineSemistableComparison.HT
