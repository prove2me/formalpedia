-- Prove2me | solution 1 for GlobalTheory.SecLimit.exists_isBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:03:09.34252+00:00
-- url     : https://prove2.me/submissions/cdb07cc4-50e0-42c7-bbc8-91bfac978704

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLimit
import Definitions.hex_e1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTwistedSectionOfCompatibleLevels
import Theorems.hex_5e.hex_e4.Thm_GlobalTheory_SecLimit_mul_mem_famVals
import Theorems.hex_2c.hex_8e.Thm_GlobalTheory_SecLimit_IsBas_transfer
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_SecLimit_isBas_of_comb
import Theorems.hex_a6.hex_53.Thm_GlobalTheory_SecLimit_pull_cst
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_SecLimit_pull_id
import Theorems.hex_cc.hex_50.Thm_GlobalTheory_SecLimit_pull_mem
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_SecLimit_pull_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.SecLimit
section Twist
variable {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (k : ℕ) (α : D.X)
variable {D k α}
set_option maxHeartbeats 1600000 in
private theorem exists_isBas_famVals_of_isPullback [IsLocalRing V] (hT : SecTwistSt) (hk : 1 ≤ k) {R : Type} [CommRing R] [IsLocalRing R]
    {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of V)} {Y : Scheme.{0}} {π : Y ⟶ D.P.A.left}
    {f : Y ⟶ Spec (CommRingCat.of R)} (H : IsPullback π f D.P.A.hom t) :
    ∃ b : Fin (k ^ D.P.g) → Vals D.P.L Y, IsBas (cst D.P.L f) (famVals D k α π) b := by
  obtain ⟨b0, hb0⟩ := (hT _ D.P k hk R t (toUnit (Over.mk t) ≫ D.c α)).1
  obtain ⟨u, hu⟩ := DVR.exists_gen_of_local D.P.L D.P.isLB (ptφ D α) ![-1, 1]
  let e := H.flip.isoPullback
  have hπ : e.hom ≫ (snd (Over.mk t) D.P.A).left = π := H.flip.isoPullback_hom_snd
  have hf : e.hom ≫ (fst (Over.mk t) D.P.A).left = f := H.flip.isoPullback_hom_fst
  let gR : R →+* Γ((Over.mk t ⊗ D.P.A).left, ⊤) :=
    (fst (Over.mk t) D.P.A).left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have hb1 : IsBas ((fn D.P.L _).comp gR) (secVals D.P.L (twφ D α (Over.mk t)) ![(k : ℤ) - 1, 1])
      (fun i => ev (b0 i)) := by
    refine isBas_of_comb D.P.isLB gR b0 (fun s => ?_)
    obtain ⟨r, hr, hru⟩ := hb0 s
    refine ⟨fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (r i), fun j => ?_, fun a ha => ?_⟩
    · rw [hr j]
      simp [gR, resTop]
      try rfl
    · have h2 := hru (fun i => (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (a i))
        (fun j => by rw [ha j]; simp [gR, resTop]; try rfl)
      funext i
      rw [← h2]
      simp
  have key := fun w => mul_mem_famVals (k := k) u hu (Over.mk t) e.hom hπ w
  have hinj : Function.Injective (pull D.P.L e.hom) :=
    Function.LeftInverse.injective (g := pull D.P.L e.inv) (fun w => by rw [pull_pull, Iso.inv_hom_id, pull_id])
  have hS : ∀ s', s' ∈ famVals D k α π ↔
      ∃ s ∈ secVals D.P.L (twφ D α (Over.mk t)) ![(k : ℤ) - 1, 1], s' = pull D.P.L e.hom s * (evU (LB.pullGen D.P.L _ _ u (π ≫ D.P.A.hom))) := by
    intro s'
    constructor
    · intro hs'
      refine ⟨pull D.P.L e.inv (s' * ↑(evU (LB.pullGen D.P.L _ _ u (π ≫ D.P.A.hom)))⁻¹), pull_mem ((key _).1 (by rw [Units.inv_mul_cancel_right]; exact hs')) e.inv (fun j => by simp), ?_⟩
      rw [pull_pull, Iso.hom_inv_id, pull_id, Units.inv_mul_cancel_right]
    · rintro ⟨s, hs, rfl⟩
      exact (key _).2 (pull_mem hs e.hom (fun j => rfl))
  exact ⟨_, IsBas.transfer (fun a => pull_cst (RingHom.id R) (by simpa using hf) a) hinj (evU (LB.pullGen D.P.L _ _ u (π ≫ D.P.A.hom))) hS hb1⟩
variable [IsLocalRing V]
end Twist
end GlobalTheory.SecLimit
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.SecLimit
variable {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (k : ℕ) (α : D.X)
variable {D k α}
variable [IsLocalRing V]
namespace GlobalTheory.SecLimit
theorem _root_.solution (hT : SecTwistSt) (hk : 1 ≤ k) {R : Type} [CommRing R] [IsLocalRing R]
    {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of V)} {Y : Scheme.{0}} {π : Y ⟶ D.P.A.left}
    {f : Y ⟶ Spec (CommRingCat.of R)} (H : IsPullback π f D.P.A.hom t) :
    ∃ b : Fin (k ^ D.P.g) → Vals D.P.L Y, IsBas (cst D.P.L f) (famVals D k α π) b := exists_isBas_famVals_of_isPullback hT hk H
end GlobalTheory.SecLimit
