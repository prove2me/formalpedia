-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.lift_of_cech_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:42.512492+00:00
-- url     : https://prove2.me/submissions/2e020c9f-4b3e-49dc-8f8b-48367e16ce9b

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_33.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpensStatement
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftProjectiveEmbeddingCompatible
import Theorems.hex_1c.hex_c4.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_secMaps_of_cover
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_congr_ofSec_of_redL
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_20.hex_98.Thm_GlobalTheory_AbLaw_SecOnR_existsUnique_glue
import Theorems.hex_a0.hex_03.Thm_GlobalTheory_AbLaw_SecOn_existsUnique_glue
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_left
import Theorems.hex_fb.hex_2c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_right
import Theorems.hex_f5.hex_4e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ij
import Theorems.hex_e0.hex_39.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ik
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_jk
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_T_thickening_affine_preimage
import Theorems.hex_d4.hex_fe.Thm_GlobalTheory_T_thickening_restriction_compatible_opens
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left) (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e))) (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℕ) (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (N 0) (d : ℤ))) (hs : VeryAmpleBy (Y 0).hom (pw (N 0) (d : ℤ)) s) (D : ∀ e, Finset (Fin (m + 1)) → (Y e).left.Opens) (hD0 : ∀ S, D 0 S = ⨅ i ∈ S, nonzeroLocus (s i)) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (hDm : ∀ e (S S' : Finset (Fin (m + 1))), S ⊆ S' → D e S' ≤ D e S) (hDi : ∀ e S j, D e (insert j S) = D e S ⊓ D e {j}) (hDc : ∀ e, ⨆ i, D e {i} = ⊤) (hDa : ∀ e S, S.Nonempty → IsAffineOpen (D e S)) (t : ℤ) (e : ℕ), (∀ (c : ∀ i j : Fin (m + 1), Tm I Y N D (d : ℤ) (e + 1) t {i, j}), (∀ i j, red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e {i, j} (c i j) = 0) → (∀ i j k, resT I Y N D (d : ℤ) hDm (e + 1) t (sub_triple_ij i j k) (c i j) + resT I Y N D (d : ℤ) hDm (e + 1) t (sub_triple_jk i j k) (c j k) = resT I Y N D (d : ℤ) hDm (e + 1) t (sub_triple_ik i j k) (c i k)) → ∃ b : ∀ i, Tm I Y N D (d : ℤ) (e + 1) t {i}, (∀ i, red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e {i} (b i) = 0) ∧ ∀ i j, c i j = resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_left i j) (b i) - resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_right i j) (b j)) → ∀ σ : LB.Sec (pw (N e) ((d : ℤ) * t)), ∃ σ' : LB.Sec (pw (N (e + 1)) ((d : ℤ) * t)), SecMaps (pullPow (v e) ((d : ℤ) * t)) σ (secPull σ' (β e)) := by
  intro R _ I Y β hβ N v hN d m s hs D hD0 hDβ hDm hDi hDc hDa t e hc σ
  have hLp : ∀ e, (pw (N e) ((d : ℤ) * t)).IsLB ∧ (pullPow (v e) ((d : ℤ) * t)).IsGen :=
    fun e => ⟨isLB_pw (hN e).1 _, pullPow_isGen (v e) _ (hN e).2⟩

  have hres : ∀ (S S' : Finset (Fin (m + 1))) (h : S ⊆ S') (x : Tm I Y N D (d : ℤ) (e + 1) t S),
      red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e S'
          (resT I Y N D (d : ℤ) hDm (e + 1) t h x) =
        resT I Y N D (d : ℤ) hDm e t h
          (red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e S x) :=
    fun S S' h x => GlobalTheory.T.thickening_restriction_compatible_opens R I Y β hβ (fun e => pw (N e) ((d : ℤ) * t))
      (fun e => pullPow (v e) ((d : ℤ) * t)) hLp e (D (e + 1) S) (D (e + 1) S') (D e S) (D e S')
      (hDβ e S).ge (hDβ e S').ge (hDm (e + 1) S S' h) (hDm e S S' h) x
  have hrr : ∀ (e : ℕ) (S S' S'' : Finset (Fin (m + 1))) (h : S ⊆ S') (h' : S' ⊆ S'')
      (x : Tm I Y N D (d : ℤ) e t S),
      resT I Y N D (d : ℤ) hDm e t h' (resT I Y N D (d : ℤ) hDm e t h x) =
        resT I Y N D (d : ℤ) hDm e t (h.trans h') x :=
    fun e S S' S'' h h' x => SecOnR.restrict_restrict _ _ _ x

  let σS : ∀ S, Tm I Y N D (d : ℤ) e t S := fun S => SecOnR.of _ _ _ (GlobalTheory.LB.ofSec σ (D e S))
  have hσS : ∀ (S S' : Finset (Fin (m + 1))) (h : S ⊆ S'),
      resT I Y N D (d : ℤ) hDm e t h (σS S) = σS S' :=
    fun S S' h => SecOn.restrict_ofSec σ (hDm e S S' h)

  have hlift : ∀ i, ∃ b : Tm I Y N D (d : ℤ) (e + 1) t {i},
      red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e {i} b = σS {i} :=
    fun i => (GlobalTheory.T.thickening_affine_preimage R I Y β hβ (fun e => pw (N e) ((d : ℤ) * t))
      (fun e => pullPow (v e) ((d : ℤ) * t)) hLp e (D (e + 1) {i}) (D e {i}) (hDβ e {i})
      (hDa (e + 1) {i} (Finset.singleton_nonempty i))).1 (σS {i})
  choose b hb using hlift
  obtain ⟨b', hb'0, hb'c⟩ := hc
    (fun i j => resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_left i j) (b i) -
      resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_right i j) (b j))
    (fun i j => by
      rw [map_sub, hres, hres, hb, hb, hσS, hσS, sub_self])
    (fun i j k => by
      simp only [map_sub, hrr]
      abel)

  have hf : ∀ i j, resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_left i j) (b i - b' i) =
      resT I Y N D (d : ℤ) hDm (e + 1) t (sub_pair_right i j) (b j - b' j) := fun i j => by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.1 (hb'c i j)
  have hfr : ∀ i, red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) ((d : ℤ) * t) e {i}
      (b i - b' i) = σS {i} := fun i => by rw [map_sub, hb, hb'0, sub_zero]

  obtain ⟨τ, hτ, -⟩ := SecOnR.existsUnique_glue (toR I Y (e + 1)) (M := pw (N (e + 1)) ((d : ℤ) * t))
    (V := ⊤) (fun i => D (e + 1) {i}) (fun _ => le_top) (hDc (e + 1)).ge (fun i => b i - b' i)
    (fun i j => by
      have hij : D (e + 1) {i} ⊓ D (e + 1) {j} ≤ D (e + 1) {i, j} := by
        rw [show ({i, j} : Finset (Fin (m + 1))) = insert i {j} from rfl, hDi (e + 1) {j} i,
          inf_comm]
      have h1 := congrArg (SecOnR.restrict (toR I Y (e + 1)) (pw (N (e + 1)) ((d : ℤ) * t)) hij)
        (hf i j)
      exact (SecOnR.restrict_restrict _ _ _ _).symm.trans
        (h1.trans (SecOnR.restrict_restrict _ _ _ _)))
  let σ' : LB.Sec (pw (N (e + 1)) ((d : ℤ) * t)) := SecOnR.topEquiv _ _ τ
  have hτσ : τ = SecOnR.of _ _ _ (GlobalTheory.LB.ofSec σ' ⊤) :=
    ((SecOn.topEquiv (pw (N (e + 1)) ((d : ℤ) * t))).symm_apply_apply τ).symm
  refine ⟨σ', secMaps_of_cover (hLp e).1 (LB.isLB_pull (hLp (e + 1)).1 (β e)) _ (hLp e).2
    (fun i => D e {i}) (hDc e) σ (secPull σ' (β e)) fun i => ?_⟩
  refine congr_ofSec_of_redL I Y β hβ (fun e => pw (N e) ((d : ℤ) * t))
    (fun e => pullPow (v e) ((d : ℤ) * t)) hLp e (D (e + 1) {i}) (D e {i}) (hDβ e {i}).ge σ' σ ?_
  have h2 : SecOnR.of (toR I Y (e + 1)) _ _ (GlobalTheory.LB.ofSec σ' (D (e + 1) {i})) = b i - b' i := by
    rw [← hτ i, hτσ]
    exact (SecOn.restrict_ofSec σ' le_top).symm
  rw [h2]
  exact hfr i
end GlobalTheory.CompanionTheory.FormalAlg.Lift
