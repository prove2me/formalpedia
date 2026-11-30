-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.rank_second_lattice_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:58:08.409415+00:00
-- url     : https://prove2.me/submissions/97426ddc-7d97-4b52-8ab4-6ac1fad6564d

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_85.hex_22.Thm_Formalism_MainNotions_EmbeddingTypes_rank_le_row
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
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (L : LocTheory)
  (nbr : Br.NBr N) (i : N.Loc) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
  (w : HeightOneSpectrum (𝓞 H.E)) (hw : w ∈ placesOver H.E (N.l i))
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (hBK : BlochKatoDim (Br.PD L nbr i w hw) (Br.LL nbr i w hw))
    (hS : Splits (Br.LL nbr i w hw) (K := Br.Kw nbr i w hw) (Qp := ℚ_[N.l i]))
    (hdeg : Br.DegW nbr i w hw)
    (hc : ∀ x, Continuous fun g => matRep (Br.loc nbr i w hw (T2O N i ρ π)) g x)
    (hcr : IsCrys (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))))
    (h0 : H0V (matRep (Br.loc nbr i w hw (T2O N i ρ π))) = ⊥)
    (hF : FilCount (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))) (m : ℕ)
    (hdual : ∀ (τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw) (a : ℤ),
      multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))) τ a =
        multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (WpO N i ρ π))) τ (-a - 1))
    (hJ : ∀ τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw, ∃ C Lo : Finset ℤ,
      (∀ a ∈ C, a < 0) ∧ Lo.card ≤ m ∧
      ∀ a, multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (WpO N i ρ π))) τ a =
        if a ∈ C ∪ Lo then 1 else 0) :
    finrank (Br.LL nbr i w hw)
      (FiniteCohomology (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))) ≤ locDeg H.E w * m := by
  have hJ' : ∀ τ : Br.Kw nbr i w hw →ₐ[ℚ_[N.l i]] Br.LL nbr i w hw, ∃ C Lo : Finset ℤ,
      (∀ a ∈ C, a < 0) ∧ Lo.card ≤ m ∧
      ∀ a, multV (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π))) τ a =
        if -a - 1 ∈ C ∪ Lo then 1 else 0 := by
    intro τ
    obtain ⟨C, Lo, hC, hLo, hmW⟩ := hJ τ
    exact ⟨C, Lo, hC, hLo, fun a => (hdual τ a).trans (hmW (-a - 1))⟩
  have h := rank_le_row (Br.PD L nbr i w hw) (matRep (Br.loc nbr i w hw (T2O N i ρ π)))
    hBK hS hc hcr h0 hF m hJ'
  unfold Br.DegW at hdeg
  first
  | (rw [← hdeg]; exact h)
  | (rw [hdeg] at h; exact h)
  | (simpa [hdeg] using h)
  | exact absurd hdeg (0 : Nat)
end Formalism.MainNotions.EmbeddingTypes
