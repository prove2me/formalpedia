-- Prove2me | solution 1 for GlobalTheory.OneBasis.TraitDescent.sec_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:58:15.555925+00:00
-- url     : https://prove2.me/submissions/3e097d94-612c-4e9f-b0a7-2d2af8159753

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_OneBasis_TraitDescent_fn_unique
import Theorems.hex_72.hex_79.Thm_GlobalTheory_OneBasis_TraitDescent_fn_span_open
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d6.hex_2a.Thm_GlobalTheory_SecPull_trF_comp
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {S F : Type} [CommRing S] [CommRing F] {fS : S →+* F} {X Y Y' : Scheme.{0}}
  {π : Y ⟶ Spec (CommRingCat.of S)} {π' : Y' ⟶ Spec (CommRingCat.of F)} {p : Y' ⟶ Y}
  (H : IsPullback p π' π (Spec.map (CommRingCat.ofHom fS))) {n : ℕ} (c : Fin n → F)
variable [Flat π] (hi : ∀ a : Fin n → S, ∑ i, fS (a i) * c i = 0 → ∀ i, a i = 0)
include H hi
variable (hc : ∀ y, ∃ a : Fin n → S, y = ∑ i, fS (a i) * c i)
include hc
namespace GlobalTheory.OneBasis.TraitDescent
theorem _root_.solution {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} (ε : K → ℤ) {φ' : K → (Y' ⟶ X)}
    (hφ : ∀ k, φ' k = p ≫ φ k) (hL : L.IsLB) (t : SecOver π' (LB.LinComb L φ' ε)) :
    ∃ d : Fin n → SecOver π (LB.LinComb L φ ε), t = ∑ i, c i • pullOver L ε H.w hφ (d i) := by
  choose a ha using fun j : K → L.ι => fn_span_open H c hi hc (wchart_eq hφ j) (LB.Sec.f t j)
  refine ⟨fun i => ⟨fun j => a j i, fun (j j' : K → L.ι) => fn_unique H c hi (U := LB.wchart L φ j ⊓ LB.wchart L φ j')
    (fun i => (Y.presheaf.map (homOfLE inf_le_left).op).hom (a j i))
    (fun i => (show Γ(Y, LB.wchart L φ j ⊓ LB.wchart L φ j') from ((LB.LinComb L φ ε).g j j').val) *
      (Y.presheaf.map (homOfLE (inf_le_right : LB.wchart L φ j ⊓ LB.wchart L φ j' ≤ _)).op).hom (a j' i))
    (fun y hy => ?_) i⟩, sec_ext' hL fun y J hJ => ?_⟩
  · have e : ∀ i, gs p y _ ((show Γ(Y, LB.wchart L φ j ⊓ LB.wchart L φ j') from ((LB.LinComb L φ ε).g j j').val) *
        (Y.presheaf.map (homOfLE (inf_le_right : LB.wchart L φ j ⊓ LB.wchart L φ j' ≤ _)).op).hom (a j' i)) =
        (Geo.Tor.trF φ ε p y j j').val * gs p y _ (a j' i) := fun i =>
      (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans
        (congrArg Units.val (gm_linComb L φ ε p y j j' hy.1 hy.2))) (gs_res _ y _ hy _))
    have e' := sec_trans t (𝟙 Y') y ((wchart_eq hφ j).ge hy.1) ((wchart_eq hφ j').ge hy.2)
    rw [ha j y hy.1, ha j' y hy.2, trF_comp hφ, Category.id_comp, Finset.mul_sum] at e'
    refine (Finset.sum_congr rfl fun i _ => congrArg _ (gs_res p y _ hy _)).trans (e'.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    exact (mul_left_comm _ _ _).trans (congrArg _ (e i).symm)
  · have hy := hJ.mem φ' (𝟙 Y')
    rw [sval_sum' hJ]
    refine (ha _ y ((wchart_eq hφ _).le hy)).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [sval_smul' hJ, Category.id_comp]
    exact congrArg _ ((gs_pullFn H.w _ _ (𝟙 Y') y hy).trans
      (congrArg (fun q => gs q y _ (a _ i)) (Category.id_comp p))).symm
end GlobalTheory.OneBasis.TraitDescent
