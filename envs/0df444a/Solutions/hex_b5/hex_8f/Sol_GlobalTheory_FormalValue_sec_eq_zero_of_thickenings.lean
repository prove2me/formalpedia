-- Prove2me | solution 1 for GlobalTheory.FormalValue.sec_eq_zero_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:07.182771+00:00
-- url     : https://prove2.me/submissions/d2d42665-7cc0-487d-824a-58ef90a7cf14

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_07.hex_e4.Thm_GlobalTheory_FormalValue_germ_eq_zero_of_thickenings
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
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
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.FormalValue
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ Ideal.jacobson ⊥) (H : Over (Sp R))
    [IsProper H.hom] {N : LB H.left} (s : LB.Sec N) (hN : ∀ y, ∃ i, y ∈ N.U i)
    (h : ∀ e j, ((fstG I e H).left.app _).hom (s.f j) = 0) (j : N.ι) : s.f j = 0 := by
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  let Z : Set H.left := {y | ∃ i, ∃ hy : y ∈ N.U i, (H.left.presheaf.germ _ y hy).hom (s.f i) = 0}
  have hZ : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨i, hy, e⟩
    obtain ⟨W, hW, iU, iV, e'⟩ := TopCat.Presheaf.germ_eq H.left.presheaf y hy hy (s.f i) 0
      (e.trans (map_zero _).symm)
    refine ⟨W, fun y' hy' => ⟨i, iU.le hy', ?_⟩, W.isOpen, hW⟩
    have e₁ := TopCat.Presheaf.germ_res_apply H.left.presheaf iU y' hy' (s.f i)
    have e₂ := TopCat.Presheaf.germ_res_apply H.left.presheaf iV y' hy' 0
    exact e₁.symm.trans ((congrArg _ e').trans (e₂.trans (map_zero _)))
  have hall : ∀ y, y ∈ Z := by
    by_contra hne
    push Not at hne
    obtain ⟨y, hy⟩ := hne
    have hc : IsClosed (H.hom '' Zᶜ) := H.hom.isClosedMap _ hZ.isClosed_compl
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal (H.hom y).asIdeal (H.hom y).2.ne_top
    let m' : Sp R := ⟨m, hm.isPrime⟩
    have h₂ : H.hom y ⤳ m' := (PrimeSpectrum.le_iff_specializes (H.hom y) m').1 hpm
    obtain ⟨y', hy', e⟩ := h₂.mem_closed hc ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hN y'
    refine hy' ⟨i, hi, germ_eq_zero_of_thickenings I H _ _ (fun e => h e i) y' hi ?_⟩
    rw [e]
    exact hI.trans (sInf_le ⟨bot_le, hm⟩)
  refine fn_ext fun y hy => ?_
  obtain ⟨i, hi, e⟩ := hall y
  have hm : (𝟙 H.left : H.left ⟶ H.left) y ∈ N.U j ⊓ N.U i := ⟨hy, hi⟩
  have e' : gs (𝟙 H.left) y (N.U i) (s.f i) = 0 := (gs_eq _ y _ hi _).trans e
  refine (gs_res _ y _ hm _).symm.trans ((congrArg (gs _ y _) (s.compat j i)).trans ((gs_mul _ y _ hm _ _).trans ?_))
  rw [gs_res _ y _ hm, e', mul_zero, gs_zero _ _ _ hy]
end GlobalTheory.FormalValue
