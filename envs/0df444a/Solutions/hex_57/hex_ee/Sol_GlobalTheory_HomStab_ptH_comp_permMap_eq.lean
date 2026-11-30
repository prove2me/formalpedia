-- Prove2me | solution 1 for GlobalTheory.HomStab.ptH_comp_permMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:49:52.248157+00:00
-- url     : https://prove2.me/submissions/7b65e5cc-904c-490d-86a8-ec9fc84b785b

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_31.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyMapEqOfInnerConj
import Definitions.hex_9c.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PtHCompPermMapOfEquivariant
import Theorems.hex_62.hex_08.Thm_GlobalTheory_HomStab_groupHomology_map_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab
namespace GlobalTheory.HomStab
theorem _root_.solution : ∀ (k G H H' X Y : Type) [CommRing k] [Group G] [Group H] [Group H'] [MulAction G X] [MulAction G Y] (φ : H →* G) (φ' : H' →* G) (σ : H' →* H) (x : X) (hx : ∀ h, φ' h • x = x) (y : Y) (hy : ∀ h, φ h • y = y) (f : X → Y) (hf : ∀ (g : G) z, f (g • z) = g • f z) (g : G), φ.comp σ = φ' → g • f x = y → (∀ h, g * φ' h = φ' h * g) → ∀ n : ℕ, ptH k φ' x hx n ≫ hMap (permMap f hf (Rep.trivial k G k)) n = groupHomology.map (A := Rep.trivial k H' k) (B := Rep.trivial k H k) σ (𝟙 (Rep.trivial k H' k)) n ≫ ptH k φ y hy n := by
  intro k G H H' X Y _ _ _ _ _ _ φ φ' σ x hx y hy f hf g hσ hgy hc n
  subst hσ
  have hfx : ∀ h, (φ.comp σ) h • f x = f x := fun h => by rw [← hf, hx]
  have hy' : ∀ h, (φ.comp σ) h • y = y := fun h => hy (σ h)
  have h1 := groupHomology.map_comp (A := Rep.trivial k H' k) (B := perm k G X) (C := perm k G Y)
    (φ.comp σ) (MonoidHom.id G) (ptMap (φ.comp σ) x hx (Rep.trivial k G k))
    (permMap f hf (Rep.trivial k G k)) n
  have hmor : (ptMap (φ.comp σ) x hx (Rep.trivial k G k) ≫
      (Rep.resFunctor (φ.comp σ)).map (permMap f hf (Rep.trivial k G k)) :
        Rep.trivial k H' k ⟶ Rep.res (φ.comp σ) (perm k G Y)) =
      ptMap (φ.comp σ) (f x) hfx (Rep.trivial k G k) := by
    ext a
    change (Finsupp.mapDomain f (Finsupp.single x (1:k))) a = (Finsupp.single (f x) (1:k)) a
    rw [Finsupp.mapDomain_single]
  have hL : ptH k (φ.comp σ) x hx n ≫ hMap (permMap f hf (Rep.trivial k G k)) n =
      groupHomology.map (φ.comp σ) (ptMap (φ.comp σ) (f x) hfx (Rep.trivial k G k)) n :=
    h1.symm.trans (congrArg (fun u => groupHomology.map (φ.comp σ) u n) hmor)
  have h2 := groupHomology.map_comp (A := Rep.trivial k H' k) (B := Rep.trivial k H k) (C := perm k G Y)
    σ φ (𝟙 (Rep.trivial k H' k)) (ptMap φ y hy (Rep.trivial k G k)) n
  have hmor2 : (𝟙 (Rep.trivial k H' k) ≫ (Rep.resFunctor σ).map (ptMap φ y hy (Rep.trivial k G k)) :
        Rep.trivial k H' k ⟶ Rep.res (φ.comp σ) (perm k G Y)) =
      ptMap (φ.comp σ) y hy' (Rep.trivial k G k) := by
    ext a
    rfl
  have hR : groupHomology.map (A := Rep.trivial k H' k) (B := Rep.trivial k H k) σ
      (𝟙 (Rep.trivial k H' k)) n ≫ ptH k φ y hy n =
      groupHomology.map (φ.comp σ) (ptMap (φ.comp σ) y hy' (Rep.trivial k G k)) n :=
    h2.symm.trans (congrArg (fun u => groupHomology.map (φ.comp σ) u n) hmor2)
  rw [hL, hR]
  symm
  refine GlobalTheory.HomStab.groupHomology_map_conj k G H' (Rep.trivial k H' k) (perm k G Y) (φ.comp σ) (φ.comp σ)
    (ptMap (φ.comp σ) (f x) hfx (Rep.trivial k G k)) (ptMap (φ.comp σ) y hy' (Rep.trivial k G k)) g
    (fun h => by rw [hc h, mul_inv_cancel_right]) (fun a => ?_) n
  subst hgy
  change Finsupp.single (g • f x) a = Finsupp.mapDomain (fun z => g • z) (Finsupp.mapRange id rfl (Finsupp.single (f x) a))
  rw [Finsupp.mapRange_id, Finsupp.mapDomain_single]
end GlobalTheory.HomStab
