-- Prove2me | solution 1 for Formalism.L2.G.Model.lpAt_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:24.523654+00:00
-- url     : https://prove2.me/submissions/b87bc144-3a0d-4c40-a571-1e423d0ef61e

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_8d.hex_50.Thm_Formalism_L2_G_Model_bc_comap
import Theorems.hex_51.hex_5c.Thm_Formalism_L2_G_Model_span_muV_top
import Theorems.hex_7f.hex_3f.Thm_Formalism_L2_G_Model_deltaS_apply
import Theorems.hex_da.hex_65.Thm_Formalism_L2_G_Model_dual_mem
import Theorems.hex_93.hex_27.Thm_Formalism_L2_G_Model_scale_mem
import Theorems.hex_05.hex_59.Thm_Formalism_L2_G_Model_bc_extO
import Theorems.hex_80.hex_b7.Thm_Formalism_L2_G_Model_bc_LeAt
import Theorems.hex_19.hex_af.Thm_Formalism_L2_G_Model_bc_Hten
import Theorems.hex_94.hex_06.Thm_Formalism_L2_G_Model_Hten_le_V
import Theorems.hex_16.hex_5a.Thm_Formalism_L2_G_Model_bc_Vsp
import Theorems.hex_da.hex_6f.Thm_Formalism_L2_G_Model_be_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b8.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt_lat
import Theorems.hex_c9.hex_44.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO_lat
import Theorems.hex_18.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_jm_HL_basis
import Theorems.hex_bb.hex_91.Thm_Formalism_MainNotions_G_LatticeSystems_jr_dim
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf O' Kf' : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf'] [Algebra O' Kf']
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {φ : O →+* O'} {φK : Kf →+* Kf'}
namespace Formalism.L2.G.Model
theorem _root_.solution (hφ : ∀ x : O, φK (algebraMap O Kf x) = algebraMap O' Kf' (φ x))
    (hS : HidaSetting p n' W Qq O Kf ι σ j w) (hS' : HidaSetting p n' W Qq O' Kf' (φK.comp ι) σ (φ.comp j) (φ w))
    (m r : ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant lam0) (t D : ℕ) (κ : ℝ) (cStar : ℕ)
    (L : Submodule W (Fin (m + 1) → Qq)) (hL : IsLattice W L)
    (h : LPprimeAt (O := O) p n' ι σ w r lam0 t D κ cStar L) :
    LPprimeAt (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t D κ cStar L := by
  classical
  have hinj : Function.Injective (algebraMap O Kf) := haveI := hS.frac_O; IsFractionRing.injective O Kf
  have hinj' : Function.Injective (algebraMap O' Kf') := haveI := hS'.frac_O; IsFractionRing.injective O' Kf'
  have bV := bc_Vsp φK lam0 hd
  set μ : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₛₗ[φK]
      MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf' := muS φK φK (fun _ => rfl) _ with hμ
  have hV : ∀ z ∈ Vsp Kf lam0, μ z ∈ Vsp Kf' lam0 := fun z hz => bV.mem hz
  set ν := muV μ (Vsp Kf lam0) (Vsp Kf' lam0) hV with hν
  have hlatE : ∀ (s : ℕ) (A : Submodule W (Fin (m + 1) → Qq)), IsLattice W A → IsLattice O (extO O ι σ s A) :=
    fun s A hA => je_extO_lat (mkG hS m r lam0 hd) (0 : Fin 1) s A hA
  have hlatL : ∀ (s : ℕ) (e : Edge W Qq (m + 1)), IsEdge p n' r e → IsLattice O (LeAt p ι σ w s e) :=
    fun s e he => je_LeAt_lat (mkG hS m r lam0 hd) (0 : Fin 1) s e he
  have hHL : ∀ A : Submodule W (Fin (m + 1) → Qq), IsLattice W A →
      BC ν (HL (O := O) ι σ lam0 A) (HL (O := O') (φK.comp ι) σ lam0 A) := fun A hA =>
    bc_comap μ _ _ hV _ _ (Hten_le_V lam0 hd _ fun s => hlatE s.val A hA)
      (bc_Hten φ φK hφ hinj hinj' lam0 hd _ _ (fun s => hlatE s.val A hA) fun s => bc_extO ι σ φ φK hφ s.val A)
  have hHLe : ∀ e : Edge W Qq (m + 1), IsEdge p n' r e →
      BC ν (HLe (O := O) p ι σ w lam0 e) (HLe (O := O') p (φK.comp ι) σ (φ w) lam0 e) := fun e he =>
    bc_comap μ _ _ hV _ _ (Hten_le_V lam0 hd _ fun s => hlatL s.val e he)
      (bc_Hten φ φK hφ hinj hinj' lam0 hd _ _ (fun s => hlatL s.val e he)
        fun s => bc_LeAt ι σ φ φK hφ p w s.val e)
  obtain ⟨I0, hI0, b0, -⟩ := jm_HL_basis (mkG hS m r lam0 hd) (0 : Fin 1) L hL
  have : Module.Finite Kf (Vsp Kf lam0) := Module.Finite.of_basis b0
  have hdim : dimV Kf' lam0 = dimV Kf lam0 :=
    (jr_dim (mkG hS' m r lam0 hd) (0 : Fin 1)).symm.trans (jr_dim (mkG hS m r lam0 hd) (0 : Fin 1))
  have hcard : Fintype.card (Fin (Module.finrank Kf (Vsp Kf lam0))) = Module.finrank Kf' (Vsp Kf' lam0) := by
    rw [Fintype.card_fin]; exact hdim.symm
  set x := Module.finBasis Kf (Vsp Kf lam0) with hxdef
  set x' := basisOfTopLeSpanOfCardEqFinrank (fun i => ν (x i)) (span_muV_top μ _ _ hV bV x) hcard with hx'def
  have hx : ∀ i, x' i = ν (x i) := fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (fun i => ν (x i)) (span_muV_top μ _ _ hV bV x) hcard) i
  set δ := deltaS φK x x' with hδ
  have hwz : ∀ z : ℤ, φK (algebraMap O Kf w ^ z) = algebraMap O' Kf' (φ w) ^ z := fun z => by
    rw [map_zpow₀, hφ]
  have hRe : ∀ e : Edge W Qq (m + 1), IsEdge p n' r e → ∀ y ∈ Re (O := O) p ι σ w r lam0 e,
      ν y ∈ Re (O := O') p (φK.comp ι) σ (φ w) r lam0 e := by
    intro e he y hy
    have h1 := scale_mem φK ν (fun y hy => (hHLe e he).mem hy) _ hy
    rw [hwz] at h1
    exact h1
  have hRe' : ∀ e : Edge W Qq (m + 1), IsEdge p n' r e → ∀ G ∈ Re' (O := O) p ι σ w r lam0 e,
      δ G ∈ Re' (O := O') p (φK.comp ι) σ (φ w) r lam0 e := by
    intro e he G hG
    have h1 := scale_mem φK δ (fun G hG => dual_mem φ φK hφ ν x x' hx _ _ (hHLe e he) G hG) _ hG
    rw [hwz] at h1
    exact h1
  have hN : ∀ A : Submodule W (Fin (m + 1) → Qq), IsLattice W A → ∀ y ∈ Nsrc (O := O) p n' ι σ w r lam0 t A,
      ν y ∈ Nsrc (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t A := by
    intro A hA y hy
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have h1 := scale_mem φK ν (fun y hy => (hHL A hA).mem hy) _ (Submodule.mem_inf.1 hy).1
      rw [hwz] at h1
      exact h1
    · rw [Submodule.mem_iInf]
      intro e
      rw [Submodule.mem_iInf]
      intro he
      exact hRe e he.1 y ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hy).2 e) he)
  have hN' : ∀ A : Submodule W (Fin (m + 1) → Qq), IsLattice W A → ∀ G ∈ Ntgt (O := O) p n' ι σ w r lam0 t A,
      δ G ∈ Ntgt (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t A := by
    intro A hA G hG
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have h1 := scale_mem φK δ (fun G hG => dual_mem φ φK hφ ν x x' hx _ _ (hHL A hA) G hG) _
        (Submodule.mem_inf.1 hG).1
      rw [hwz] at h1
      exact h1
    · rw [Submodule.mem_iInf]
      intro e
      rw [Submodule.mem_iInf]
      intro he
      exact hRe' e he.1 G ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hG).2 e) he)
  obtain ⟨M, e, F, h1, h2, h3, n, hn, u, Mat, hu⟩ := h
  refine ⟨M, e, fun i => ν (F i), h1, fun i => hN _ (h1 i).1.1 _ (h2 i), ?_, n, ?_, ?_⟩
  · intro i e' he' hs hne
    have h4 := scale_mem φK ν (hRe e' he') _ (h3 i e' he' hs hne)
    rw [hwz] at h4
    exact h4
  · rw [hdim]; exact hn
  · have hbe : ∀ (i : Fin M) (Gd : Module.Dual Kf (Vsp Kf lam0)),
        be p r lam0 (ν (F i)) (δ Gd) = φK (be p r lam0 (F i) Gd) := by
      intro i Gd
      unfold be
      have h5 : ((p : Kf') ^ Ar r lam0) • ν (F i) = ν (((p : Kf) ^ Ar r lam0) • F i) := by
        rw [map_smulₛₗ, map_zpow₀, map_natCast]
      rw [h5]
      exact deltaS_apply φK ν x x' hx Gd _
    refine ⟨Fintype.linearCombination O' (fun l : Fin n =>
      (⟨δ (u (Pi.single l 1)).1, hN' L hL _ (u (Pi.single l 1)).2⟩ :
        ↥(Ntgt (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t L))), Mat.map φ, ?_⟩
    intro y jj
    have e1 : ∀ i : Fin M, be p r lam0 (ν (F i)) ((Fintype.linearCombination O' (fun l : Fin n =>
        (⟨δ (u (Pi.single l 1)).1, hN' L hL _ (u (Pi.single l 1)).2⟩ :
          ↥(Ntgt (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t L))) y :
          ↥(Ntgt (O := O') p n' (φK.comp ι) σ (φ w) r lam0 t L)) : Module.Dual Kf' (Vsp Kf' lam0)) =
        ∑ l, algebraMap O' Kf' (y l) * φK (be p r lam0 (F i) (u (Pi.single l 1)).1) := by
      intro i
      rw [Fintype.linearCombination_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [be_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hbe]
    have e2 : ∀ l : Fin n, ∑ i, algebraMap O' Kf' (φ (Mat jj i)) * φK (be p r lam0 (F i) (u (Pi.single l 1)).1) =
        algebraMap O' Kf' (φ ((p : O) ^ D * (Pi.single l (1 : O) : Fin n → O) jj)) := by
      intro l
      rw [← hφ, ← hu (Pi.single l 1) jj, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hφ]
    simp only [e1, Matrix.map_apply]
    calc ∑ i, algebraMap O' Kf' (φ (Mat jj i)) *
          ∑ l, algebraMap O' Kf' (y l) * φK (be p r lam0 (F i) (u (Pi.single l 1)).1)
        = ∑ l, algebraMap O' Kf' (y l) *
          ∑ i, algebraMap O' Kf' (φ (Mat jj i)) * φK (be p r lam0 (F i) (u (Pi.single l 1)).1) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ l, algebraMap O' Kf' (y l) *
          algebraMap O' Kf' (φ ((p : O) ^ D * (Pi.single l (1 : O) : Fin n → O) jj)) := by
          simp only [e2]
      _ = algebraMap O' Kf' ((p : O') ^ D * y jj) := by
          rw [Finset.sum_eq_single jj]
          · rw [Pi.single_eq_same, mul_one, map_pow, map_natCast, ← map_mul, mul_comm]
          · intro l _ hl
            rw [Pi.single_eq_of_ne hl.symm, mul_zero, map_zero, map_zero, mul_zero]
          · intro hjj
            exact absurd (Finset.mem_univ jj) hjj
end Formalism.L2.G.Model
