-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.bdy_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:45.675923+00:00
-- url     : https://prove2.me/submissions/722b4a92-caa4-4ac1-8864-7e81a9ce8677

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_c9.hex_ac.Thm_UpperTheory_Cb_ConeDifferentials_res_gen
import Theorems.hex_a9.hex_86.Thm_UpperTheory_Cb_ConeDifferentials_aug_gen
import Theorems.hex_68.hex_01.Thm_UpperTheory_Cb_ConeDifferentials_Lh_gen
import Theorems.hex_62.hex_ff.Thm_UpperTheory_Cb_ConeDifferentials_key_zero
import Theorems.hex_76.hex_09.Thm_UpperTheory_Cb_ConeDifferentials_eq_on_sup
import Theorems.hex_5f.hex_71.Thm_UpperTheory_Cb_ConeDifferentials_disc_d
import Theorems.hex_a2.hex_4f.Thm_UpperTheory_Cb_ConeDifferentials_bdy_succ
import Theorems.hex_3a.hex_c6.Thm_UpperTheory_Cb_ConeDifferentials_Qh_gen
import Theorems.hex_a5.hex_01.Thm_P2M_UpperTheory_Cb_ConeDifferentials_pa___d30ebf694df6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh) {T W : Scheme.{0}ᵒᵖ} (f : T ⟶ W) {R : Type} [CommRing R]
  {Y : Type} (π : ∀ n, Sx (hoc Z) n T → Y) (e : Y → (Z.flip.obj W).Elements)
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution {P : PSh} (a : hoc Z ⟶ disc.obj P) (e : P.obj T → (Z.flip.obj W).Elements)
    {n : ℕ} (z : (((chainsP R).obj (hoc Z)).X n).obj T) (hc : Cyc _ n T z)
    (hb : Bdy _ n T ((((chainsP R).map a).f n).app T |>.hom z))
    (hz : Sup (hoc Z) n T z {s | Good Z f (pa Z a T) e s}) :
    Bdy ((chainsP R).obj (hoc Z)) n W (((((chainsP R).obj (hoc Z)).X n).map f).hom z) := by
  cases n with
  | succ k => exact bdy_succ Z f (pa Z a T) e (fun k s i => pa_δ Z a T k s i) z hc hz
  | zero =>
    obtain ⟨y, hy⟩ := hb
    have ha0 : ((((chainsP R).map a).f 0).app T).hom z = 0 := by
      rw [← hy]
      exact disc_d P T y
    have hgen : ∀ s ∈ {s | Good Z f (pa Z a T) e s},
        ((((((chainsP R).obj (hoc Z)).d 1 0).app W).hom ∘ₗ Lh Z f (pa Z a T) e R 0) +
          Qh (R := R) Z e ∘ₗ ((((chainsP R).map a).f 0).app T).hom) (gen (hoc Z) 0 T s) =
        ((((chainsP R).obj (hoc Z)).X 0).map f).hom (gen (hoc Z) 0 T s) := by
      intro s hs
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Lh_gen,
        key_zero Z f _ e R s hs, aug_gen, Qh_gen, res_gen, sub_add_cancel]
    have hA := eq_on_sup _ _ hgen z hz
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, ha0, map_zero,
      add_zero] at hA
    exact ⟨_, hA⟩
end UpperTheory.Cb.ConeDifferentials
