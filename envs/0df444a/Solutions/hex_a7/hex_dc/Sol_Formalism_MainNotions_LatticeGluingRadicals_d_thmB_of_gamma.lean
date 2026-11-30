-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_thmB_of_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:27.097865+00:00
-- url     : https://prove2.me/submissions/fddf6251-8d7e-4e88-abbb-274f399b1989

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_e7.hex_d2.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_starConj
import Theorems.hex_cb.hex_ad.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_isComplex
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_card
import Theorems.hex_6f.hex_dc.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_form_ext
import Theorems.hex_82.hex_ad.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_prod_emb
import Theorems.hex_1c.hex_03.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_chSh_nonneg
import Theorems.hex_41.hex_56.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_invSh_nonneg
import Theorems.hex_48.hex_35.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_chSh_conj
import Theorems.hex_1e.hex_72.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_invSh_conj
import Theorems.hex_cf.hex_91.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_exists_nonreal
import Theorems.hex_aa.hex_b3.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_gamma_form
import Theorems.hex_06.hex_ba.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_gamma_place
import Theorems.hex_d6.hex_e0.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_scalar_of_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d7.hex_56.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_thmB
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (D : D7) (Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D) (T T' g : ℕ) (F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T)
    (F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T') (β : (hS D).V ≃ₗ[D.host.E] (hS D).V)
    (hT : 3 ≤ T) (hT' : 3 ≤ T') (hg : 1 ≤ g)
    (h2' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F') (h2'' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F'')
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (hS D).hT) (hN : d_NormalsAgree Λ F F' F'' β)
    (a b c d : D.host.E) (G1 : d_IsGamma Λ F F' F'' β a b c d)
    (G2 : ∀ p ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (D.host.E × D.host.E)),
      (a * p.1 + b * p.2, c * p.1 + d * p.2) ∈ (Formalism.HermitianLatticeCounting.LocalIntegralStructure.ZZ g : Set (D.host.E × D.host.E)))
    (G3 : ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → ((T : 𝓞 D.host.E) ∈ P ∨ (T' : 𝓞 D.host.E) ∈ P) →
      Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (a - 1) T ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P c T ∧ Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P b T' ∧
        Formalism.HermitianLatticeCounting.LocalIntegralStructure.LocIn P (d - 1) T') :
    Formalism.MainNotions.S.UnitaryVolumeMass.ThmB D Λ T T' g F F' F'' β := by
  set X : (D.host.E →+* ℂ) → ℝ := fun τ =>
    chSh T T' F F' τ * invSh T T' F F'' τ + invSh T T' F F' τ * chSh T T' F F'' τ with hX
  have hX0 : ∀ τ, 0 ≤ X τ := fun τ =>
    add_nonneg (mul_nonneg (d_chSh_nonneg F F' τ) (d_invSh_nonneg F F'' τ))
      (mul_nonneg (d_invSh_nonneg F F' τ) (d_chSh_nonneg F F'' τ))
  have hXc : ∀ τ, X (ComplexEmbedding.conjugate τ) = X τ := by
    intro τ
    simp only [hX, d_chSh_conj, d_invSh_conj]
  have hform : ∀ (φ : D.host.E →+* ℂ) (u v : ℂ),
      (T : ℝ) * ‖φ a * u + φ b * v‖ ^ 2 - (T' : ℝ) * ‖φ c * u + φ d * v‖ ^ 2 =
        (T : ℝ) * ‖u‖ ^ 2 - (T' : ℝ) * ‖v‖ ^ 2 := by
    intro φ u v
    obtain ⟨ε, hε⟩ := d_exists_nonreal D φ
    have hE := d_gamma_form h2' h2'' hβ hN G1 φ
    refine d_form_ext (φ a) (φ b) (φ c) (φ d) (φ ε) T T' hε ?_ ?_ ?_ ?_ u v
    · simpa only [map_add, map_mul, map_one, map_zero] using hE 1 0
    · simpa only [map_add, map_mul, map_one, map_zero] using hE 0 1
    · simpa only [map_add, map_mul, map_one, map_zero] using hE 1 1
    · simpa only [map_add, map_mul, map_one, map_zero] using hE ε 1
  have hcore := Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.thmB D.host.E (starRingEnd D.host.E)
    (fun φ x => d_starConj D φ x) (d_isComplex D) T T' g a b c d (fun w => X w.embedding) hT hT' hg
    hform G2 G3 (fun w => hX0 _)
    (fun w => by
      rw [← InfinitePlace.norm_embedding_eq w c]
      exact d_gamma_place (by omega) (by omega) h2' h2'' hβ hN G1 w.embedding)
  rcases hcore with ⟨ha, hb, hc, hd⟩ | hbig
  · left
    subst ha hb hc hd
    exact d_scalar_of_one h2' h2'' G1
  · right
    rw [d_card D] at hbig
    unfold placeProd
    rw [d_prod_emb (d_isComplex D) X hXc hX0]
    exact hbig
end Formalism.MainNotions.LatticeGluingRadicals
