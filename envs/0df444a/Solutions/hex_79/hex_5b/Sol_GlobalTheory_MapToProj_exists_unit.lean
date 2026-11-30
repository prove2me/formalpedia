-- Prove2me | solution 1 for GlobalTheory.MapToProj.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:16.293642+00:00
-- url     : https://prove2.me/submissions/46f22a10-3c1d-45ab-a210-60498fa697ce

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_af.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sec_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.MapToProj
open MvPolynomial TopologicalSpace SecRingIso LBGerm
variable {R : Type} [CommRing R] {X X' Y Z : Scheme.{0}} {H : LB X} {H' : LB X'} {n : ℕ}
  {s : Fin (n + 1) → H.Sec} {s' : Fin (n + 1) → H'.Sec}
namespace GlobalTheory.MapToProj
theorem _root_.solution {φ : X' ⟶ X} (h : Propor s s' φ (𝟙 X')) (hc : ⨆ i, nonzeroLocus (s' i) = ⊤) (k : H.ι)
    (k' : H'.ι) : ∃ u : Γ(X', (H.pull φ).U (fun _ => k) ⊓ H'.U k')ˣ, ∀ j z, φ z ∈ H.U k → z ∈ H'.U k' →
      gs φ z _ ((s j).f k) = (gm (𝟙 X') z _ u).val * gs (𝟙 X') z _ ((s' j).f k') := by
  let V : X'.Opens := (H.pull φ).U (fun _ => k) ⊓ H'.U k'
  let W : Fin (n + 1) → X'.Opens := fun i => V ⊓ nonzeroLocus (s' i)
  have l₁ : ∀ i, W i ≤ φ ⁻¹ᵁ H.U k := fun i x hx => mem_pull.1 hx.1.1
  have l₂ : ∀ i, W i ≤ H'.U k' := fun i x hx => hx.1.2
  have un : ∀ i y, y ∈ W i → IsUnit (gs (𝟙 X') y _ ((s' i).f k')) := fun i y hy =>
    (mem_nonzeroLocus_iff_isUnit _ (l₂ i hy)).1 hy.2
  have hu : ∀ i, IsUnit (resG X' (l₂ i) ((s' i).f k')) := fun i =>
    X'.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      have := un i y hy
      rw [← gs_res (𝟙 X') y (l₂ i) hy, gs_eq _ y _ hy] at this
      exact this
  obtain ⟨v, hv⟩ : ∃ v : ∀ i, Γ(X', W i), ∀ j (y : X') i, y ∈ W i →
      gs φ y _ ((s j).f k) = gs (𝟙 X') y _ (v i) * gs (𝟙 X') y _ ((s' j).f k') := by
    refine ⟨fun i => resG X' (l₁ i) ((φ.app _).hom ((s i).f k)) * ((hu i).unit⁻¹).val, fun j y i hy => ?_⟩
    have e : gs (𝟙 X') y _ (resG X' (l₁ i) ((φ.app _).hom ((s i).f k)) * ((hu i).unit⁻¹).val) *
        gs (𝟙 X') y _ ((s' i).f k') = gs φ y _ ((s i).f k) := by
      rw [← gs_res (𝟙 X') y (l₂ i) hy ((s' i).f k'), ← gs_mul _ y _ hy, _root_.mul_assoc, (hu i).val_inv_mul,
        _root_.mul_one, gs_res _ y _ hy, gs_pull (𝟙 X') φ y _ (l₁ i hy), Category.id_comp]
    refine (un i y hy).mul_right_cancel ?_
    rw [(h y).2 j i k k' (l₁ i hy) (l₂ i hy), ← e]
    ring
  have cov : ∀ y ∈ V, ∃ i, y ∈ W i := fun y hy => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc.ge (Set.mem_univ y))
    exact ⟨i, hy, hi⟩
  obtain ⟨c, hc', -⟩ := DVR.sec_glue V W (fun _ => inf_le_left) (fun y hy => Opens.mem_iSup.2 (cov y hy)) v
    (fun a b => fn_ext fun y hy => by
      rw [gs_res _ y _ hy, gs_res _ y _ hy]
      exact (un a y hy.1).mul_right_cancel ((hv a y a hy.1).symm.trans (hv a y b hy.2)))
  have hcv : ∀ j y, y ∈ V → gs φ y _ ((s j).f k) = gs (𝟙 X') y V c * gs (𝟙 X') y _ ((s' j).f k') :=
    fun j y hy => by
      obtain ⟨i, hi⟩ := cov y hy
      rw [hv j y i hi, ← hc' i, gs_res _ y _ hi]
  have uc : IsUnit c := X'.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    obtain ⟨i, hi⟩ := cov y hy
    have := (mem_nonzeroLocus_iff_pull _ φ y (l₁ i hi)).1 (((h y).1 i).2 hi.2)
    rw [hcv i y hy] at this
    have := isUnit_of_mul_isUnit_left this
    rw [gs_eq _ y _ hy] at this
    exact this
  refine ⟨uc.unit, fun j z hk hk' => ?_⟩
  have hz : z ∈ V := ⟨mem_pull.2 hk, hk'⟩
  rw [← gs_unit _ z V hz]
  exact hcv j z hz
end GlobalTheory.MapToProj
