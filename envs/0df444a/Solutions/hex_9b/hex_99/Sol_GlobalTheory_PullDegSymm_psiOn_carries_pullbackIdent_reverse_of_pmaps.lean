-- Prove2me | solution 1 for GlobalTheory.PullDegSymm.psiOn_carries_pullbackIdent_reverse_of_pmaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:17:08.749606+00:00
-- url     : https://prove2.me/submissions/b02944f4-46ed-4d28-8021-a3cf1ae4ca45

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_d1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegIdentitySymm
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_ArcSpecialise_psiOn_generic
import Theorems.hex_cd.hex_2d.Thm_GlobalTheory_PullDegSymm_carriesAt_iff
import Theorems.hex_f9.hex_4e.Thm_GlobalTheory_PullDegSymm_gw_revIso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PullDegSymm
open GlobalTheory GlobalTheory.PullDegSymm
namespace GlobalTheory.PullDegSymm
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} (p : PullIdent (RingHom.id R) D D')
    {W : (Spec (CommRingCat.of R)).Opens} (ψW : PsiOn D W) {g : (TK R).left ⟶ (TW W).left}
    (hg : g ≫ W.ι = jK R ≫ GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R)) (ψW' : PsiOn D' W)
    (hψ : ∀ χ : D'.X, PMaps p.w (K := PUnit) (fun _ => (toUnit (TW W) ≫ D'.c χ).left)
      (fun _ => (toUnit (TW W) ≫ D.c (p.xe χ)).left) (fun _ => -1) (ψW'.psi χ) (ψW.psi (p.xe χ)) (𝟙 _))
    (χ : D.X) (χ' : D'.X) (hχ : p.xe χ' = χ) (hx : D.xK χ ≫ Finv p = g ≫ (toUnit (TW W) ≫ D'.c χ').left) :
    CarriesAt D'.P.L D.P.L (Finv p) (wInv p) (D.xK χ) (g ≫ (toUnit (TW W) ≫ D'.c χ').left) hx (-1) (D.psi χ)
      (LB.pullGen D'.P.L _ _ (ψW'.psi χ') g) := by
  subst hχ
  rw [carriesAt_iff]
  intro y j jD h₁ h₂
  have hgj : g ≫ W.ι = jK R := by rw [hg, specOf_id', Category.comp_id]
  have hP : g ≫ (toUnit (TW W) ≫ D.c (p.xe χ')).left = D.xK (p.xe χ') := by
    show g ≫ W.ι ≫ (D.c (p.xe χ')).left = jK R ≫ (D.c (p.xe χ')).left
    rw [← Category.assoc, hgj]
  have m₁ : (toUnit (TW W) ≫ D'.c χ').left (g y) ∈ D'.P.L.U j :=
    (congrArg (fun f => f y ∈ D'.P.L.U j) hx).mp h₁
  have m₂ : p.F ((toUnit (TW W) ≫ D'.c χ').left (g y)) ∈ D.P.L.U jD := by
    have : p.F ((toUnit (TW W) ≫ D'.c χ').left (g y)) = D.xK (p.xe χ') y := by
      have e := congrArg (fun f => f y) hx
      exact (congrArg p.F e.symm).trans (base_cancel (Finv_F p) _)
    rw [this]; exact h₂
  have k := hψ χ' (TK R).left g y (fun _ => jD) (fun _ => j) (fun _ => m₂) (fun _ => m₁)
  rw [Category.comp_id, Fintype.prod_unique] at k
  obtain ⟨J, hJ, eJ⟩ := exists_good D.P.L D.P.isLB y (fun _ : PUnit => D.xK (p.xe χ')) (fun _ => jD)
    (fun _ _ _ => rfl) (fun _ => h₂)
  have v := GlobalTheory.ArcSpecialise.psiOn_generic ψW (p.xe χ') g (𝟙 _) (by rw [hgj, Category.id_comp]) hJ
  rw [val_of _ g y J (fun _ => jD) (fun _ => by rw [hP]; exact eJ PUnit.unit),
    val_of _ (𝟙 _) y J (fun _ => jD) (fun _ => by rw [Category.id_comp]; exact eJ PUnit.unit)] at v
  have a₁ := gm_pullGen D'.P.L _ _ (ψW'.psi χ') g (𝟙 _) y (fun _ => j) (Set.mem_iInter.2 fun _ => m₁)
  rw [Category.id_comp] at a₁
  have key : ∀ {G : Type} [CommGroup G] (A B C E : G), C = A ^ (-1 : ℤ) * B → C = E → B = A⁻¹ ^ (-1 : ℤ) * E := by
    intro G _ A B C E h₁ h₂
    rw [← h₂, h₁]; group
  refine a₁.trans ?_
  rw [show gw (wInv p) (D.xK (p.xe χ')) y j jD = _ from gw_revIso p.w (Finv_F p) _ y j jD h₁ h₂, hx]
  exact key _ _ _ _ k v
end GlobalTheory.PullDegSymm
