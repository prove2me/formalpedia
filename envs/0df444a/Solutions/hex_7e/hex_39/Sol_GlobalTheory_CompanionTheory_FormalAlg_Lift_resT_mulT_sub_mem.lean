-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.resT_mulT_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:00:50.405995+00:00
-- url     : https://prove2.me/submissions/08b25cc8-8a08-492a-adf3-e49a46ef0715

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_33.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpensStatement
import Definitions.hex_d7.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsGenerate
import Theorems.hex_aa.hex_cb.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_mem_smul_top_of_redL
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_map_mul_sub_mul
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_map_mem_smul_top
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_d4.hex_fe.Thm_GlobalTheory_T_thickening_restriction_compatible_opens
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))) (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℕ) (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (N 0) (d : ℤ))) (hs : VeryAmpleBy (Y 0).hom (pw (N 0) (d : ℤ)) s) (D : ∀ e, Finset (Fin (m + 1)) → (Y e).left.Opens) (hD0 : ∀ S, D 0 S = ⨅ i ∈ S, nonzeroLocus (s i)) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (hDm : ∀ e (S S' : Finset (Fin (m + 1))), S ⊆ S' → D e S' ≤ D e S) (hDi : ∀ e S j, D e (insert j S) = D e S ⊓ D e {j}) (hDc : ∀ e, ⨆ i, D e {i} = ⊤) (hDa : ∀ e S, S.Nonempty → IsAffineOpen (D e S)) (sh : ∀ e (j : Fin (m + 1)) (S : Finset (Fin (m + 1))), SecOn (pw (N e) (d : ℤ)) (D e S)) (hsh0 : ∀ j S, S.Nonempty → sh 0 j S = GlobalTheory.LB.ofSec (s j) (D 0 S)) (hshp : ∀ e j S, S.Nonempty → red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) (d : ℤ) e S (SecOnR.of _ _ _ (sh (e + 1) j S)) = SecOnR.of _ _ _ (sh e j S)) (hshu : ∀ e i S, i ∈ S → ∃ y : SecOn (pw (N e) (-(d : ℤ))) (D e S), secMulOn rfl (sh e i S) y = oneOn (N e) (add_neg_cancel (d : ℤ)) (D e S)) (j : Fin (m + 1)) (e : ℕ) (t : ℤ) (S S' : Finset (Fin (m + 1))) (h : S ⊆ S') (a : Tm I Y N D (d : ℤ) e t S), S.Nonempty → resT I Y N D (d : ℤ) hDm e (t + 1) h (mulT I Y N D (d : ℤ) e t S (sh e j S) a) - mulT I Y N D (d : ℤ) e t S' (sh e j S') (resT I Y N D (d : ℤ) hDm e t h a) ∈ I • (⊤ : Submodule R (Tm I Y N D (d : ℤ) e (t + 1) S')) := by
  intro R _ I Y β hβ N v hN d m s hs D hD0 hDβ hDm hDi hDc hDa sh hsh0 hshp hshu j e t S S' h a hS
  have hS' : S'.Nonempty := hS.mono h

  have key : ∀ e : ℕ, SecOnR.restrict (toR I Y e) (pw (N e) (d : ℤ)) (hDm e S S' h)
        (SecOnR.of _ _ _ (sh e j S)) - SecOnR.of (toR I Y e) _ _ (sh e j S') ∈
      I • (⊤ : Submodule R (SecOnR (toR I Y e) (pw (N e) (d : ℤ)) (D e S'))) := by
    intro e
    induction e with
    | zero =>
      have : SecOnR.restrict (toR I Y 0) (pw (N 0) (d : ℤ)) (hDm 0 S S' h)
          (SecOnR.of _ _ _ (sh 0 j S)) - SecOnR.of (toR I Y 0) _ _ (sh 0 j S') = 0 := by
        rw [hsh0 j S hS, hsh0 j S' hS', sub_eq_zero]
        exact GlobalTheory.LB.map_ofSec (s j) (hDm 0 S S' h)
      rw [this]
      exact Submodule.zero_mem _
    | succ e ih =>
      refine mem_smul_top_of_redL I Y β hβ (fun e => pw (N e) (d : ℤ))
        (fun e => pullPow (v e) (d : ℤ))
        (fun e => ⟨isLB_pw (hN e).1 _, pullPow_isGen (v e) _ (hN e).2⟩) e (D (e + 1) S')
        (D e S') (hDβ e S') (hDa (e + 1) S' hS') _ ?_
      rw [map_sub]
      have h1 := GlobalTheory.T.thickening_restriction_compatible_opens R I Y β hβ (fun e => pw (N e) (d : ℤ))
        (fun e => pullPow (v e) (d : ℤ))
        (fun e => ⟨isLB_pw (hN e).1 _, pullPow_isGen (v e) _ (hN e).2⟩) e (D (e + 1) S)
        (D (e + 1) S') (D e S) (D e S') (hDβ e S).ge (hDβ e S').ge (hDm (e + 1) S S' h)
        (hDm e S S' h) (SecOnR.of _ _ _ (sh (e + 1) j S))
      have h2 := hshp e j S hS
      have h3 := hshp e j S' hS'
      rw [h1]
      erw [h2, h3]
      exact ih
  have hmem := map_mem_smul_top I
    (mulRight (toR I Y e) (show (d : ℤ) + (d : ℤ) * t = (d : ℤ) * (t + 1) by ring)
      ((SecOnR.of _ _ _).symm (resT I Y N D (d : ℤ) hDm e t h a))) (key e)
  convert hmem using 1
  refine SecOnR.ext fun (i : (N e).ι) => ?_
  exact map_mul_sub_mul (rs (Y e).left (inf_le_inf_right ((N e).U i) (hDm e S S' h)))
    (SecOnR.coord a i) (GlobalTheory.LB.coord (sh e j S) i) (GlobalTheory.LB.coord (sh e j S') i)
end GlobalTheory.CompanionTheory.FormalAlg.Lift
