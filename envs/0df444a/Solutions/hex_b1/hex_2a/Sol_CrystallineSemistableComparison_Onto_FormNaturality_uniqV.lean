-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormNaturality.uniqV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:18:43.696777+00:00
-- url     : https://prove2.me/submissions/4ddfe9fe-11dc-4076-abcb-231f8d58462f

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}
namespace CrystallineSemistableComparison.Onto.FormNaturality
theorem _root_.solution {V' : Y.Opens} {a : ℕ} (z : ∀ s : ComposableArrows (inU q V').FullSubcategory a, (s.obj (Fin.last a)).obj.B)
    (c c' : HV q V' a a)
    (hc : Rep ((thFil (smFun Y q) (a : ℤ)).res (inU q V').ι) ((thFil (smFun Y q) ((a : ℤ) + 1)).res (inU q V').ι) z c)
    (hc' : Rep ((thFil (smFun Y q) (a : ℤ)).res (inU q V').ι) ((thFil (smFun Y q) ((a : ℤ) + 1)).res (inU q V').ι) z c') :
    c = c' := by
  obtain ⟨f, hf, rfl, hfs⟩ := hc
  obtain ⟨f', hf', rfl, hfs'⟩ := hc'
  have e : f = f' := funext fun s => Subtype.ext ((hfs s).trans (hfs' s).symm)
  subst e
  rfl
end CrystallineSemistableComparison.Onto.FormNaturality
