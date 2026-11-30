-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_main_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:41:45.860128+00:00
-- url     : https://prove2.me/submissions/72352392-3d62-4f28-b7f4-97303207b530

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
import Theorems.hex_15.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_range
import Theorems.hex_71.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_inj
import Theorems.hex_6b.hex_04.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_norm_ne
import Theorems.hex_dc.hex_40.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_main_abs
import Theorems.hex_8a.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_orth
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_nrm_iota
import Theorems.hex_84.hex_70.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_form_left
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_form_right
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) {Q₁ Q₂ : Submodule E S.V} (e1 : finrank E Q₁ = e) (e2 : finrank E Q₂ = e)
    (p1 : ∀ τ : E →+* ℂ, ∀ x ∈ Q₁, x ≠ 0 → 0 < nrm S τ x)
    (p2 : ∀ τ : E →+* ℂ, ∀ x ∈ Q₂, x ≠ 0 → 0 < nrm S τ x)
    {L₁ L₂ : Submodule (𝓞 E) S.V} (f1 : L₁.FG) (f2 : L₂.FG) (sp1 : spanE S L₁ = Q₁) (sp2 : spanE S L₂ = Q₂)
    (bb : S.V →ₗ⋆[E] S.V →ₗ[E] E) (hnd : ∀ y ∈ Q₂, (∀ x ∈ Q₁, bb x y = 0) → y = 0) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x ∈ L₁, ∀ y ∈ L₂, ∃ o : 𝓞 E, bb x y = (g : E) * (o : E))
    (hbd : ∀ τ : E →+* ℂ, ∀ x ∈ Q₁, ∀ y ∈ Q₂,
      ‖τ (bb x y)‖ ≤ 2 * Real.sqrt (nrm S τ x) * Real.sqrt (nrm S τ y)) :
    (g : ℝ) ^ (e * finrank ℚ E) ≤ 2 ^ (e * finrank ℚ E) * latDet S L₁ * latDet S L₂ := by
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  have an : ∀ (Q : Submodule E S.V), (∀ τ : E →+* ℂ, ∀ x ∈ Q, x ≠ 0 → 0 < nrm S τ x) →
      ∀ x ∈ Q, x ≠ 0 → S.hT x x ≠ 0 := by
    intro Q hQ x hx hx0 h
    have := hQ τ₀ x hx hx0
    simp [nrm, h] at this
  obtain ⟨u, hou, hu0, huQ, hus⟩ := j_exists_orth e Q₁ e1 (an Q₁ p1)
  obtain ⟨w, how, hw0, hwQ, hws⟩ := j_exists_orth e Q₂ e2 (an Q₂ p2)
  have hpu : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (u i) := fun τ i => p1 τ (u i) (huQ i) (hu0 i)
  have hpw : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (w i) := fun τ i => p2 τ (w i) (hwQ i) (hw0 i)
  have hιu : ∀ x, j_iota u x ∈ Q₁ := fun x => by rw [← hus, ← j_iota_range]; exact ⟨x, rfl⟩
  have hιw : ∀ y, j_iota w y ∈ Q₂ := fun y => by rw [← hws, ← j_iota_range]; exact ⟨y, rfl⟩
  have hlw : LinearIndependent E w :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := S.hT) (LinearMap.isOrthoᵢ_def.2 how) (j_norm_ne hS hpw)
  have hsum : ∀ (x y : Fin e → E),
      ∑ i, star (x i) * ∑ j, (Matrix.of fun i j => bb (u i) (w j)) i j * y j =
        bb (j_iota u x) (j_iota w y) := by
    intro x y
    rw [j_form_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [j_form_right]
    rfl
  refine j_main_abs hS hou how hpu hpw f1 f2 (sp1.trans hus.symm) (sp2.trans hws.symm)
    (Matrix.of fun i j => bb (u i) (w j)) ?_ g hg ?_ ?_
  · intro h0
    obtain ⟨y, hy0, hBy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hall : ∀ X ∈ Q₁, bb X (j_iota w y) = 0 := by
      intro X hX
      have hq' : X ∈ LinearMap.range (j_iota u) := by rw [j_iota_range, hus]; exact hX
      obtain ⟨x, rfl⟩ := hq'
      rw [← hsum]
      apply Finset.sum_eq_zero
      intro i _
      have := congrFun hBy i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [this, mul_zero]
    have hY0 : j_iota w y = 0 := hnd _ (hιw y) hall
    exact hy0 (j_iota_inj hlw (by rw [hY0, map_zero]))
  · intro x y hx hy
    rw [hsum]
    exact hint _ hx _ hy
  · intro τ x j
    have : ∑ i, star (x i) * (Matrix.of fun i j => bb (u i) (w j)) i j = bb (j_iota u x) (w j) :=
      (j_form_left bb u x (w j)).symm
    rw [this, ← j_nrm_iota hS hou τ x]
    exact hbd τ _ (hιu x) _ (hwQ j)
end Formalism.MainNotions.LatticeGluingRadicals
