-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.localisation_grSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:23:25.300172+00:00
-- url     : https://prove2.me/submissions/987e104a-9faa-47c0-a06c-8f3be838ed7a

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_c3.hex_64.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_tower
import Theorems.hex_dd.hex_6f.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_ofSec
import Theorems.hex_bd.hex_e6.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_zero
import Theorems.hex_0f.hex_06.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_core_kill
import Theorems.hex_78.hex_66.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_core_extend
import Theorems.hex_b9.hex_15.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_X_pow_smul
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_1b.hex_59.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_redL_restrict
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))) (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℕ) (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (N 0) (d : ℤ))) (hs : VeryAmpleBy (Y 0).hom (pw (N 0) (d : ℤ)) s) (D : ∀ e, Finset (Fin (m + 1)) → (Y e).left.Opens) (hD0 : ∀ S, D 0 S = ⨅ i ∈ S, nonzeroLocus (s i)) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (hDm : ∀ e (S S' : Finset (Fin (m + 1))), S ⊆ S' → D e S' ≤ D e S) (hDi : ∀ e S j, D e (insert j S) = D e S ⊓ D e {j}) (hDc : ∀ e, ⨆ i, D e {i} = ⊤) (hDa : ∀ e S, S.Nonempty → IsAffineOpen (D e S)) (sh : ∀ e (j : Fin (m + 1)) (S : Finset (Fin (m + 1))), SecOn (pw (N e) (d : ℤ)) (D e S)) (hsh0 : ∀ j S, S.Nonempty → sh 0 j S = GlobalTheory.LB.ofSec (s j) (D 0 S)) (hshp : ∀ e j S, S.Nonempty → red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d : ℤ) e S (SecOnR.of _ _ _ (sh (e + 1) j S)) = SecOnR.of _ _ _ (sh e j S)) (hshu : ∀ e i S, i ∈ S → ∃ y : SecOn (pw (N e) (-(d : ℤ))) (D e S), secMulOn rfl (sh e i S) y = oneOn (N e) (add_neg_cancel (d : ℤ)) (D e S)) (hc : ∀ e S, OperatorsCommute (ι := Fin (m + 1)) (R := R) (A := fun t => Tm I Y N D (d : ℤ) e t S) fun j t => mulT I Y N D (d : ℤ) e t S (sh e j S)), (∀ e S j t (a : Tm I Y N D (d : ℤ) e t S), S.Nonempty → resT I Y N D (d : ℤ) hDm e t (Finset.subset_insert j S) a = 0 → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) R) ^ k • GrSum.of (hc e S) t a = 0) ∧ (∀ e S j t (b : Tm I Y N D (d : ℤ) e t (insert j S)), S.Nonempty → ∃ (k : ℕ) (t' : ℤ) (a : Tm I Y N D (d : ℤ) e t' S), GrSum.of (hc e (insert j S)) t' (resT I Y N D (d : ℤ) hDm e t' (Finset.subset_insert j S) a) = (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) R) ^ k • GrSum.of (hc e (insert j S)) t b) := by
  intro R _ I Y β hβ N v hN d m s hs D hD0 hDβ hDm hDi hDc hDa sh hsh0 hshp hshu hc
  have key1 : ∀ e S j, S.Nonempty → D e (insert j S) = nvl (sh e j S) := fun e S j hS =>
    (nvl_tower I Y β hβ N v hN D hDβ (d : ℤ) S (fun e => sh e j S) (fun e => hshp e j S hS)
      (fun e => D e (insert j S)) (fun e => hDβ e _) (by
        rw [hsh0 j S hS, nvl_ofSec, hD0, hD0, Finset.iInf_insert, inf_comm]) e).symm
  have key2 : ∀ e S j, S.Nonempty → nvl (sh e j (insert j S) - SecOn.restrict (pw (N e) (d : ℤ))
      (hDm e S (insert j S) (Finset.subset_insert j S)) (sh e j S)) = ⊥ := fun e S j hS => by
    refine nvl_tower I Y β hβ N v hN D hDβ (d : ℤ) (insert j S)
      (fun e => sh e j (insert j S) - SecOn.restrict (pw (N e) (d : ℤ))
        (hDm e S (insert j S) (Finset.subset_insert j S)) (sh e j S)) (fun e => ?_)
      (fun _ => ⊥) (fun e => rfl) ?_ e
    · have h1 := hshp e j (insert j S) (Finset.insert_nonempty j S)
      have h2 := hshp e j S hS
      have h3 := redL_restrict R I Y β hβ (fun e => pw (N e) (d : ℤ)) (fun e => pullPow (v e) (d : ℤ))
        (fun e => ⟨isLB_pw (hN e).1 _, pullPow_isGen (v e) _ (hN e).2⟩) e (D (e + 1) S)
        (D (e + 1) (insert j S)) (D e S) (D e (insert j S)) (hDβ e S).ge (hDβ e _).ge
        (hDm (e + 1) S (insert j S) (Finset.subset_insert j S))
        (hDm e S (insert j S) (Finset.subset_insert j S)) (SecOnR.of _ _ _ (sh (e + 1) j S))
      have h3' : red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d : ℤ) e (insert j S)
          (SecOnR.restrict _ _ (hDm (e + 1) S (insert j S) (Finset.subset_insert j S))
            (SecOnR.of _ _ _ (sh (e + 1) j S))) =
          SecOnR.restrict _ _ (hDm e S (insert j S) (Finset.subset_insert j S))
            (red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d : ℤ) e S
              (SecOnR.of _ _ _ (sh (e + 1) j S))) := h3
      rw [h2] at h3'
      exact (map_sub _ _ _).trans (congrArg₂ (· - ·) h1 h3')
    · rw [hsh0 j _ (Finset.insert_nonempty j S), hsh0 j S hS, SecOn.restrict_ofSec, sub_self,
        nvl_zero]
  refine ⟨?_, ?_⟩
  · intro e S j t a hS ha
    obtain ⟨i0, hi0⟩ := id hS
    obtain ⟨y, hy⟩ := hshu e i0 S hi0
    obtain ⟨k, hk⟩ := core_kill (hN e).1 (hDa e S hS) (sh e i0 S) (sh e j S) y hy
      (hDm e S _ (Finset.subset_insert j S)) (key1 e S j hS) t _ rfl a ha
    obtain ⟨c, hc1, hc2⟩ := exists_X_pow_smul I Y N D (d : ℤ) e S (fun j => sh e j S) (hc e S) j t a k
      (t + k) rfl
    refine ⟨k, ?_⟩
    have hc0 : c = 0 := GlobalTheory.LB.sec_ext fun i => (hc2 i).trans (hk i)
    rw [hc1, hc0, map_zero]
  · intro e S j t b hS
    obtain ⟨i0, hi0⟩ := id hS
    obtain ⟨y, hy⟩ := hshu e i0 S hi0
    obtain ⟨k, a, ha⟩ := core_extend (hN e).1 (hDa e S hS) (sh e i0 S) (sh e j S) y hy
      (hDm e S _ (Finset.subset_insert j S)) (key1 e S j hS) (sh e j (insert j S)) (key2 e S j hS) t b
    obtain ⟨c, hc1, hc2⟩ := exists_X_pow_smul I Y N D (d : ℤ) e (insert j S)
      (fun j' => sh e j' (insert j S)) (hc e (insert j S)) j t b k (t + k) rfl
    refine ⟨k, t + k, a, ?_⟩
    rw [hc1]
    congr 1
    exact GlobalTheory.LB.sec_ext fun i => (ha i).trans (hc2 i).symm
end GlobalTheory.CompanionTheory.FormalAlg.Lift
