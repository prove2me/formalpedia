-- Prove2me | solution 1 for GlobalTheory.IntegralGt.exists_finset_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:49.97404+00:00
-- url     : https://prove2.me/submissions/563eb07d-0dd8-4321-857c-215e971d7cea

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.IntegralGt
namespace GlobalTheory.IntegralGt
theorem _root_.solution {V C : Type} [CommRing V] [CommRing C] [IsLocalRing C] (j : V →+* C) {X : Scheme.{0}}
    (q : X ⟶ Sp V) [LocallyOfFiniteType q] (c : Sp C ⟶ X) (hc : c ≫ q = spMap j) :
    ∃ s : Finset C, ∀ (W : Type) [CommRing W] (φ : V →+* W) (io : W →+* C), Function.Injective io → io.comp φ = j →
      (∀ x ∈ s, x ∈ io.range) → ∃ c' : Sp W ⟶ X, spMap io ≫ c' = c ∧ c' ≫ q = spMap φ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (c (cpt C))) isOpen_univ
  have hU : IsAffineOpen U := hU
  have ht : ⊤ ≤ c ⁻¹ᵁ U := (top_le_iff_cpt c U).2 hx
  have hft : (q.appLE ⊤ U le_top).hom.FiniteType :=
    q.finiteType_appLE (isAffineOpen_top _) hU le_top
  let := (q.appLE ⊤ U le_top).hom.toAlgebra
  obtain ⟨t, hgen⟩ := (show Algebra.FiniteType Γ(Sp V, ⊤) Γ(X, U) from hft).out
  let v := (GlobalTheory.Points.valMap c U ht).hom
  refine ⟨t.image v, fun W _ φ io hio hj hs => ?_⟩
  have hall : ∀ f, v f ∈ io.range := fun f => by
    have hf : f ∈ Algebra.adjoin Γ(Sp V, ⊤) (t : Set Γ(X, U)) := hgen ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact hs _ (Finset.mem_image_of_mem _ hx)
    | algebraMap a =>
      obtain ⟨a, rfl⟩ := (Scheme.ΓSpecIso (CommRingCat.of V)).commRingCatIsoToRingEquiv.symm.surjective a
      refine ⟨φ a, ?_⟩
      rw [← RingHom.comp_apply, hj, ← GlobalTheory.Points.valR_constFn_of_over q j c hc U ht a, GlobalTheory.Points.valR_eq c U ht]
      rfl
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e : W ≃+* io.range := RingEquiv.ofBijective io.rangeRestrict
    ⟨fun a b h => hio (congrArg Subtype.val h), io.rangeRestrict_surjective⟩
  let ψ : Γ(X, U) →+* W := e.symm.toRingHom.comp (v.codRestrict io.range hall)
  have hψ : io.comp ψ = v := RingHom.ext fun f => congrArg Subtype.val (e.apply_symm_apply ⟨v f, hall f⟩)
  have h1 : spMap io ≫ Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec = c := by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
    exact GlobalTheory.Points.specMap_valMap_fromSpec hU c ht
  refine ⟨_, h1, ?_⟩
  obtain ⟨θ, hθ⟩ := Spec.map_surjective ((Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec) ≫ q)
  have h2 : θ ≫ CommRingCat.ofHom io = CommRingCat.ofHom j := Spec.map_injective (by
    rw [Spec.map_comp, hθ, ← Category.assoc, h1, hc])
  rw [← hθ]
  congr 1
  ext a
  exact hio ((congrArg (fun k => k.hom a) h2).trans (congrArg (fun k => k a) hj).symm)
end GlobalTheory.IntegralGt
