-- Prove2me | solution 1 for CrystallineSemistableComparison.RelativeAugmentedComplex.col_upTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:48.00264+00:00
-- url     : https://prove2.me/submissions/9f374980-ead1-4329-a222-472971502c84

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_08.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TerminalRes
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.RelativeAugmentedComplex
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {I : Type t} [Category.{t'} I] (π : C ⥤ I) (F : C ⥤ ModuleCat.{w} R)
variable {C' : Type u'} [Category.{v'} C'] {F} {F' : C' ⥤ ModuleCat.{w'} R} (m : Mor F F' (RingHom.id R))
namespace CrystallineSemistableComparison.RelativeAugmentedComplex
theorem _root_.solution (s : R) (p q : ℕ) (h : ∀ i, UpTo s ((relMor π m i).pull q)) : UpTo s (((relHom π m).col p).mapH q) := by
  constructor
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ q).1 x
    have ha' : ∀ i, d (relF π F _) q (a i) = 0 := fun i => congrFun ha i
    have hb := ((CrystallineSemistableComparison.P.cls_surj ((relCx (m.G ⋙ π) F').dcx.col p) q).2.1 (((relHom π m).col p).f q a)
      (by rw [Cx.Hom.comm, ha, map_zero])).1 hx
    have key : ∀ i, s • a i ∈ (cx (relF π F (i.obj (Fin.last p)))).B q := fun i => by
      refine ((CrystallineSemistableComparison.P.cls_surj (cx (relF π F _)) q).2.1 (s • a i) (by rw [map_smul]; exact (congrArg _ (ha' i)).trans (smul_zero _))).1 ?_
      refine (h _).1 ((cx (relF π F _)).cls (a i) (ha' i)) ?_
      refine ((CrystallineSemistableComparison.P.cls_surj (cx (relF (m.G ⋙ π) F' _)) q).2.1 ((relMor π m _).pullC q (a i))
        (by change d _ q _ = 0; rw [Mor.d_pullC, ha', map_zero])).2 ?_
      cases q with
      | zero => exact congrFun (show ((relHom π m).col p).f 0 a = 0 from hb) i
      | succ q => obtain ⟨y, hy⟩ := hb; exact ⟨y i, congrFun hy i⟩
    refine ((CrystallineSemistableComparison.P.cls_surj ((relCx π F).dcx.col p) q).2.1 (s • a) (by rw [map_smul, ha, smul_zero])).2 ?_
    cases q with
    | zero => exact funext fun i => key i
    | succ q => choose y hy using key; exact ⟨y, funext hy⟩
  · intro x
    obtain ⟨b, hb, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ q).1 x
    have hb' : ∀ i, d (relF (m.G ⋙ π) F' _) q (b i) = 0 := fun i => congrFun hb i
    have key : ∀ i : ComposableArrows I p, ∃ a : Cn (relF π F (i.obj (Fin.last p))) q, d _ q a = 0 ∧
        (relMor π m _).pullC q a - (show Cn (relF (m.G ⋙ π) F' (i.obj (Fin.last p))) q from s • b i) ∈ (cx (relF (m.G ⋙ π) F' (i.obj (Fin.last p)))).B q := fun i => by
      obtain ⟨y, hy⟩ := (h _).2 ((cx (relF (m.G ⋙ π) F' _)).cls (b i) (hb' i))
      obtain ⟨a, ha, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ q).1 y
      exact ⟨a, ha, ((CrystallineSemistableComparison.P.cls_surj (cx (relF (m.G ⋙ π) F' _)) q).2.2.1 _ (s • b i)
        (by change d _ q ((relMor π m _).pullC q a) = 0; rw [Mor.d_pullC, show d _ q a = 0 from ha, map_zero])
        (by rw [map_smul]; exact (congrArg _ (hb' i)).trans (smul_zero _))).1 hy⟩
    choose a ha hab using key
    refine ⟨((relCx π F).dcx.col p).cls a (funext ha), ?_⟩
    refine ((CrystallineSemistableComparison.P.cls_surj ((relCx (m.G ⋙ π) F').dcx.col p) q).2.2.1 (((relHom π m).col p).f q a) (s • b)
      (by rw [Cx.Hom.comm]; exact (congrArg _ (funext ha)).trans (map_zero _)) (by rw [map_smul, hb, smul_zero])).2 ?_
    cases q with
    | zero => exact funext fun i => hab i
    | succ q => choose y hy using hab; exact ⟨y, funext hy⟩
end CrystallineSemistableComparison.RelativeAugmentedComplex
