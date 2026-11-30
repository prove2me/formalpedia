-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.gen_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:19:39.142345+00:00
-- url     : https://prove2.me/submissions/8e824e28-b1be-41e2-8146-fa47e512d7c8

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_c4.hex_1a.Thm_UpperTheory_Cb_BimoduleProjections_Same_symm
import Theorems.hex_6f.hex_f3.Thm_UpperTheory_Cb_BimoduleProjections_Same_trans
import Theorems.hex_e6.hex_ee.Thm_UpperTheory_Cb_BimoduleProjections_same_of
import Theorems.hex_c5.hex_48.Thm_UpperTheory_Cb_BimoduleProjections_unit_of
import Theorems.hex_5f.hex_2e.Thm_UpperTheory_Cb_BimoduleProjections_smooth_snd
import Theorems.hex_be.hex_02.Thm_UpperTheory_Cb_BimoduleProjections_same_img
import Theorems.hex_11.hex_33.Thm_UpperTheory_Cb_BimoduleProjections_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_56.hex_2c.Thm_UpperTheory_Cb_BimoduleProjections_range_comp_sub
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {k : Type} [Field k] (hq : IsUnit (q : k))
    {B Y0 Y1 : Scheme.{0}} [IsIntegral B] (b : B ⟶ Sp k) (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (V : B.Opens) (hp : SmP p V)
    (hg : SmP (g ≫ p) V) {L : Type} [Field L] [IsAlgClosed L] (x : Sp L ⟶ B) (hx : Set.range x ⊆ V) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (y : Sp F ⟶ B), Set.range y ⊆ V ∧ (∀ u, y u = genericPoint B) ∧
      Same q i p g x y := by
  obtain ⟨T, _, _, _, τ, hAIC, hSH, hF, hR, hc, hgen⟩ := exists_strictHenselian_absolutely_closed_local_ring (x (IsLocalRing.closedPoint L))
  have := hp.1
  have := hg.1
  have hτ : Set.range τ ⊆ V := by
    rintro _ ⟨w, rfl⟩
    have h1 : τ w ⤳ τ (IsLocalRing.closedPoint T) := (IsLocalRing.specializes_closedPoint w).map τ.continuous
    rw [hc] at h1
    exact h1.mem_open V.2 (hx ⟨_, rfl⟩)
  have hqT : IsUnit (q : T) := unit_of hq b τ
  let c : Sp (IsLocalRing.ResidueField T) ⟶ Sp T := Spec.map (CommRingCat.ofHom (IsLocalRing.residue T))
  let j : Sp (FractionRing T) ⟶ Sp T := Spec.map (CommRingCat.ofHom (algebraMap T (FractionRing T)))
  have := smooth_snd p V hp.2 τ hτ
  have := smooth_snd (g ≫ p) V hg.2 τ hτ
  have s1 : Same q i p g τ (c ≫ τ) :=
    same_of p g τ c (h2 q T hSH hqT (pullback.snd p τ) i) (h2 q T hSH hqT (pullback.snd (g ≫ p) τ) i)
      (h2 q T hSH hqT (𝟙 _) i)
  have s2 : Same q i p g τ (j ≫ τ) :=
    same_of p g τ j (h3 q T hAIC hqT (pullback.snd p τ) i) (h3 q T hAIC hqT (pullback.snd (g ≫ p) τ) i)
      (h3 q T hAIC hqT (𝟙 _) i)
  have hcl : c (IsLocalRing.closedPoint (IsLocalRing.ResidueField T)) = IsLocalRing.closedPoint T :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue T)
  have s3 : Same q i p g x (c ≫ τ) :=
    same_img h2 h3 p g V hp hg (unit_of hq b x) (unit_of hq b (c ≫ τ)) x (c ≫ τ) hx (range_comp_sub c τ hτ)
      (IsLocalRing.closedPoint L) (IsLocalRing.closedPoint (IsLocalRing.ResidueField T)) (by change x _ = τ (c _); rw [hcl, hc])
  exact ⟨FractionRing T, inferInstance, hF, j ≫ τ, range_comp_sub j τ hτ, hgen, s3.trans (s1.symm.trans s2)⟩
end UpperTheory.Cb.BimoduleProjections
