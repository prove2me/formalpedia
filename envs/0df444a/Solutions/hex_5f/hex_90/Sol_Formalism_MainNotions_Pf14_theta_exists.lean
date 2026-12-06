-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.theta_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:59.880486+00:00
-- url     : https://prove2.me/submissions/e8a792c2-ea5d-4425-96fd-f6761402b088

import Definitions.hex_9c.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudXOfY
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_c9.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SourcePrimitiveIntegrality
import Theorems.hex_9a.hex_ce.Thm_Formalism_L2_G_Model_flat_Ar
import Theorems.hex_4e.hex_66.Thm_Formalism_L2_G_Model_flat_lam
import Theorems.hex_a1.hex_a9.Thm_Formalism_L2_G_Model_gen_A
import Theorems.hex_78.hex_7e.Thm_Formalism_L2_G_Model_gen_R
import Theorems.hex_2a.hex_67.Thm_Formalism_L2_G_Model_gen_equiv
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_9f.hex_ab.Thm_Formalism_L2_G_Model_mem_scale2
import Theorems.hex_10.hex_bd.Thm_Formalism_L2_G_Model_tens_Le
import Theorems.hex_9a.hex_6f.Thm_Formalism_L2_G_Model_tensor_lattice_twist_eq
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det)
open Formalism.L2.G.Model (thF)
theorem solution (p n' : ℕ) [Fact p.Prime] (W Qq O Kf : Type) [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field Kf] [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (hS : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ)
    (m r : ℕ) (vec : Fin n' → Bool) (d : Fin n' → ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hr1 : 1 ≤ r) (hr2 : r < m + 1) (hfl : IsFlat vec d lam0)
    (h : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit h.det) :
    letI : Algebra (WF p n') O := algOfIdent j φ
    ∃ Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf lam0),
      IsFlatIdent ι σ w φ r d lam0 vec h Θ ∧ IsTrueTheta hS d lam0 vec h Θ := by
  open Formalism.L2.G.Model in
  letI : Algebra (WF p n') O := algOfIdent j φ
  have hw := w_ne hS
  have hm : 1 ≤ m := by omega
  have hlam := flat_lam vec d lam0 hfl
  have hV : VS Kf m vec d = Vsp Kf lam0 := by
    unfold VS Vsp
    congr 1
    funext s
    rw [hlam s, if_pos (letterWt_anti _ _ _)]
  obtain ⟨Θ0, hΘ0⟩ := gen_equiv hS m hm vec d (fun x => la_tw ι σ x.val h) (fun x => la_tw_det _ _ _ _ hh)
  let Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf lam0) :=
    Θ0.trans ((LinearEquiv.ofEq _ _ hV).restrictScalars O)
  have hΘ : ∀ F, ((Θ F : ↥(Vsp Kf lam0)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
      thF hS m vec (fun x => la_tw ι σ x.val h) F.1 := fun F => hΘ0 F
  have hH : ∀ Λ : Fin n' → Submodule O (Fin (m + 1) → Kf), Hten O lam0 Λ =
      tensorLat O Kf (fun x => H0 O m (letterWt m (d x) (vec x)) (Λ x)) := by
    intro Λ
    unfold Hten
    congr 1
    funext s
    rw [hlam s]
  refine ⟨Θ, ⟨?_, ?_⟩, hΘ⟩
  · intro F
    rw [gen_A hS m hm vec d (fun x => la_tw ι σ x.val h) (fun x => la_tw_det _ _ _ _ hh) F.1 F.2, ← hΘ F,
      ← tensor_lattice_twist_eq hS m vec d (fun x => x) h hh, ← hH]
    rfl
  · intro g hg e he F i
    have h1 : InWjRg p n' O w r (flatLetters vec) g F.1 i ↔
        ∃ y ∈ tensorLat O Kf (fun s : Fin n' => nablaLTw O Kf m (letterWt m (d s) (vec s))
            (Mx ι σ w φ r (fun x : Fin n' => x) h g s)),
          thF hS m vec (fun x => la_tw ι σ x.val h) F.1 =
            (algebraMap O Kf w ^ ((i : ℤ) - (Avec vec d : ℤ))) • y :=
      gen_R hS φ hφ m hm r (flatLetters vec) (fun x => x) (fun _ => rfl) d h hh g hg F.1 F.2 i
    rw [h1, ← hΘ F, ← tens_Le hS φ m r vec d (fun x => x) h hh g hg e he, ← hH]
    have h2 := mem_scale2 (O := O) (Vsp Kf lam0)
      (Hten O lam0 fun s => LeAt p ι σ w s.val e) (algebraMap O Kf w ^ (i : ℤ))
      (algebraMap O Kf w ^ (-Ar r lam0)) (zpow_ne_zero _ hw) (zpow_ne_zero _ hw) (Θ F)
    have e1 : algebraMap O Kf w ^ (i : ℤ) * algebraMap O Kf w ^ (-Ar r lam0) = algebraMap O Kf w ^
        ((i : ℤ) - (Avec vec d : ℤ)) := by
      rw [← zpow_add₀ hw, ← sub_eq_add_neg, flat_Ar r hr1 hr2 vec d lam0 hfl]
    rw [e1] at h2
    exact h2.symm
