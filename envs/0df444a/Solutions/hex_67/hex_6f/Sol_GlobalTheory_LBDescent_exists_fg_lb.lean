-- Prove2me | solution 1 for GlobalTheory.LBDescent.exists_fg_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:41.297869+00:00
-- url     : https://prove2.me/submissions/af23aac9-aa31-40e2-91f0-b6c87b9ea28b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_d8.hex_e0.Thm_GlobalTheory_LBDescent_exists_lb_of_isLimit
import Theorems.hex_30.hex_15.Thm_GlobalTheory_FGAbove_isFiltered
import Theorems.hex_e7.hex_fc.Thm_GlobalTheory_isAffineHom_baseChangeMap
import Theorems.hex_4b.hex_bd.Thm_GlobalTheory_nonempty_isLimit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent
namespace GlobalTheory.LBDescent
theorem _root_.solution {k : Type} [Field k] {C : Type} [CommRing C] [Algebra k C] {B X : Scheme.{0}}
    (pB : B ⟶ Sp k) [QuasiCompact pB] [QuasiSeparated pB] (p : X ⟶ Sp C) (φ : X ⟶ B)
    (hX : IsPullback φ p pB (spMap (algebraMap k C))) (L : LB X) (hL : L.IsLB) :
    ∃ (R : Subalgebra k C) (M : LB (pullback pB (spMap (algebraMap k R))))
      (ρ : X ⟶ pullback pB (spMap (algebraMap k R))), R.FG ∧ M.IsLB ∧ ρ ≫ pullback.fst _ _ = φ ∧
      ρ ≫ pullback.snd _ _ = p ≫ spMap R.val.toRingHom ∧ LBIso L (M.pull ρ) := by
  have h : (⊥ : Subalgebra k C).FG := Subalgebra.fg_bot
  have := FGAbove.isFiltered h
  obtain ⟨hc⟩ := nonempty_isLimit_baseChange pB h
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom ((baseChangeDiagram (⊥ : Subalgebra k C) pB).map f) :=
    fun _ => isAffineHom_baseChangeMap pB _
  have q : ∀ (A : Type) [CommRing A] [Algebra k A], CompactSpace ↥(pullback pB (spMap (algebraMap k A))) ∧
      QuasiSeparatedSpace ↥(pullback pB (spMap (algebraMap k A))) := by
    intro A _ _
    have q₁ : QuasiCompact (pullback.snd pB (spMap (algebraMap k A))) :=
      quasiCompact_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›
    have q₂ : QuasiSeparated (pullback.snd pB (spMap (algebraMap k A))) :=
      quasiSeparated_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›
    exact ⟨QuasiCompact.compactSpace_of_compactSpace (pullback.snd pB (spMap (algebraMap k A))),
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd pB (spMap (algebraMap k A)))⟩
  have : ∀ i, CompactSpace ((baseChangeDiagram (⊥ : Subalgebra k C) pB).obj i) := fun i =>
    (q i.unop.1).1
  have : ∀ i, QuasiSeparatedSpace ((baseChangeDiagram (⊥ : Subalgebra k C) pB).obj i) := fun i =>
    (q i.unop.1).2
  have hc' : IsLimit (schemeConeOfFamily (baseChangeDiagram (⊥ : Subalgebra k C) pB) (X := X)
      (fun R => hX.isoPullback.hom ≫ baseChangeMap pB R.unop.1.val)
      (fun {R T} f => (Category.assoc _ _ _).trans (congrArg _ (baseChangeMap_comp pB
        (Subalgebra.inclusion (show T.unop.1 ≤ R.unop.1 from leOfHom f.unop)) R.unop.1.val)))) :=
    hc.ofIsoLimit (Cone.ext hX.isoPullback.symm fun R => (hX.isoPullback.inv_hom_id_assoc _).symm)
  obtain ⟨R, M, hM, hI⟩ := exists_lb_of_isLimit _ _ _ hc' L hL
  refine ⟨R.unop.1, M, hX.isoPullback.hom ≫ baseChangeMap pB R.unop.1.val, R.unop.2.1, hM, ?_, ?_, hI⟩
  · rw [Category.assoc, baseChangeMap_fst, IsPullback.isoPullback_hom_fst]
  · rw [Category.assoc, baseChangeMap_snd, IsPullback.isoPullback_hom_snd_assoc]
end GlobalTheory.LBDescent
