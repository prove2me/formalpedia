-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.kcol_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:45.732184+00:00
-- url     : https://prove2.me/submissions/f83d3526-2846-4c42-bdbb-4590f8c5a13e

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_7a.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_B2_colH_pl
import Theorems.hex_6c.hex_f7.Thm_Formalism_MainNotions_LemmaBAlt_B2_colH_tan
import Theorems.hex_93.hex_8b.Thm_Formalism_MainNotions_LemmaBAlt_B2_Kcol_eq_KG
import Theorems.hex_e2.hex_bb.Thm_Formalism_MainNotions_LemmaBAlt_B2_map_KG
import Theorems.hex_8a.hex_e1.Thm_Formalism_MainNotions_LemmaBAlt_B2_mkDat_o
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable (R : Type*) [CommRing R] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hNK : N + r ≤ K) (hom : StrictAnti om)
    (hpos : ∀ i, 0 < om i) (P : PPath (r + K) N LL B) (c : ℤ) (J : Finset (Fin (r + K))) :
    (∀ m ∈ (Kcol R P.mu c N J).support, oc om P.mu c ≤ monWt LL om m) ∧
    weightedHomogeneousComponent (symWt (r := r) (K := K) LL om) (oc om P.mu c) (Kcol R P.mu c N J) =
      plTanCol R P.mu c J := by
  have h0 : if 1 ≤ c then (mkDat R LL B om hom hpos P c).hs 0 = 0
      else (mkDat R LL B om hom hpos P c).hs 0 = r + K := by
    have e0 : (mkDat R LL B om hom hpos P c).hs 0 = colH (P.mu 0) c := hsOf_eq P.mu c 0 (by omega)
    rw [e0, P.zero]
    unfold colH
    split_ifs with hc
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _; simp; omega
    · rw [Finset.filter_true_of_mem (fun m _ => by simp; omega)]; simp
  obtain ⟨hA, hD⟩ := (mkDat R LL B om hom hpos P c).low c (by omega) h0 J
  rw [mkDat_o] at hA hD
  have hK : (mkDat R LL B om hom hpos P c).Kf c N = Kcol R P.mu c N := (Kcol_eq_KG R P.mu c N le_rfl).symm
  rw [hK] at hA hD
  refine ⟨fun m hm => ?_, ?_⟩
  · by_contra hlt
    exact (MvPolynomial.mem_support_iff.mp hm) (hA m (not_le.mp hlt))
  · rw [hD]
    unfold plTanCol
    congr 1
    · rw [Kcol_eq_KG R (plPart P.mu) c N le_rfl]
      have := map_KG (rename (plVar (N := N) (r := r) (K := K)) :
        MvPolynomial (Fin N × Fin r) R →ₐ[R] MvPolynomial (Fin N × Fin (r + K)) R).toRingHom c
        (hsOf (plPart P.mu) c) (xOf R N r) N (Jp J)
      refine Eq.trans ?_ this.symm
      have e1 : hsOf (plPart P.mu) c = fun j => min ((mkDat R LL B om hom hpos P c).hs j) r := by
        funext j; exact colH_pl (P.dom _) c
      have e2 : (fun (j : ℕ) (m : Fin r) => (rename (plVar (N := N) (r := r) (K := K)) :
          MvPolynomial (Fin N × Fin r) R →ₐ[R] MvPolynomial (Fin N × Fin (r + K)) R).toRingHom (xOf R N r j m)) =
          fun j a => (mkDat R LL B om hom hpos P c).x j (Fin.castAdd K a) := by
        funext j a
        show (rename (plVar (N := N) (r := r) (K := K))) (xOf R N r j a) = xOf R N (r + K) j (Fin.castAdd K a)
        unfold xOf; split_ifs <;> simp [plVar]
      rw [e1, e2]; rfl
    · rw [Kcol_eq_KG R (tanPart P.mu) c N le_rfl]
      have := map_KG (rename (tanVar (N := N) (r := r) (K := K)) :
        MvPolynomial (Fin N × Fin K) R →ₐ[R] MvPolynomial (Fin N × Fin (r + K)) R).toRingHom c
        (hsOf (tanPart P.mu) c) (xOf R N K) N (Jt J)
      refine Eq.trans ?_ this.symm
      have e1 : hsOf (tanPart P.mu) c = fun j => (mkDat R LL B om hom hpos P c).hs j - r := by
        funext j; exact colH_tan (P.dom _) c
      have e2 : (fun (j : ℕ) (m : Fin K) => (rename (tanVar (N := N) (r := r) (K := K)) :
          MvPolynomial (Fin N × Fin K) R →ₐ[R] MvPolynomial (Fin N × Fin (r + K)) R).toRingHom (xOf R N K j m)) =
          fun j b => (mkDat R LL B om hom hpos P c).x j (Fin.natAdd r b) := by
        funext j b
        show (rename (tanVar (N := N) (r := r) (K := K))) (xOf R N K j b) = xOf R N (r + K) j (Fin.natAdd r b)
        unfold xOf; split_ifs <;> simp [tanVar]
      rw [e1, e2]; rfl
end Formalism.MainNotions.LemmaBAlt.B2
