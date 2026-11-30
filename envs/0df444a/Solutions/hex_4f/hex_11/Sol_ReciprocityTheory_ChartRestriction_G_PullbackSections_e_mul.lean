-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.e_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:21.819784+00:00
-- url     : https://prove2.me/submissions/52684842-0ed5-48df-9b68-2b1bd81f8572

import Definitions.hex_7a.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Theorems.hex_28.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_hermC_symm
import Theorems.hex_8c.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ortho_gram
import Theorems.hex_96.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_inv_coord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt X x) (hx : X.IsOrtho x) (hdet : ∀ τ : X.Ψ, (mat x τ).det ≠ 0)
    (τ : X.Ψ) (a : Fin r) :
    A.e τ a = ((sgn X.p0 a : ℂ) * hermC τ.1 X.Gm (A.e τ a) (col (mat x τ) a)) • col (mat x τ) a := by
  have hzero : ∀ b, b ≠ a → hermC τ.1 X.Gm (A.e τ a) (col (mat x τ) b) = 0 := by
    intro b hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hmem : col (mat x τ) b ∈
          Submodule.span ℂ (Set.range fun c : Fin a => A.e τ (Fin.castLE a.2.le c)) := by
        rw [A.e_flag τ a a.2.le]
        exact Submodule.subset_span ⟨⟨b, hlt⟩, rfl⟩
      have hker : Submodule.span ℂ (Set.range fun c : Fin a => A.e τ (Fin.castLE a.2.le c)) ≤
          LinearMap.ker (hLin τ.1 X.Gm (A.e τ a)) := by
        rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        show hermC τ.1 X.Gm (A.e τ (Fin.castLE a.2.le c)) (A.e τ a) = 0
        rw [A.e_orth, if_neg]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castLE] at this
        omega
      have h0 : hermC τ.1 X.Gm (col (mat x τ) b) (A.e τ a) = 0 := hker hmem
      rw [hermC_symm τ.1 X.Gm X.Gm_herm, h0, map_zero]
    · have hle : (a : ℕ) + 1 ≤ r := a.2
      have hmem : A.e τ a ∈
          Submodule.span ℂ (Set.range fun c : Fin ((a : ℕ) + 1) => col (mat x τ) (Fin.castLE hle c)) := by
        rw [← A.e_flag τ ((a : ℕ) + 1) hle]
        exact Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩
      have hker : Submodule.span ℂ (Set.range fun c : Fin ((a : ℕ) + 1) => col (mat x τ) (Fin.castLE hle c)) ≤
          LinearMap.ker (hLin τ.1 X.Gm (col (mat x τ) b)) := by
        rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        show hermC τ.1 X.Gm (col (mat x τ) (Fin.castLE hle c)) (col (mat x τ) b) = 0
        rw [ortho_gram X x hx, if_neg]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castLE] at this
        have := c.2
        omega
      exact hker hmem
  have hw := inv_coord X x hx τ (hdet τ) (A.e τ a)
  have he : A.e τ a = (mat x τ).mulVec ((mat x τ)⁻¹.mulVec (A.e τ a)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet τ)), Matrix.one_mulVec]
  obtain ⟨y, hy⟩ : ∃ y, y = (mat x τ)⁻¹.mulVec (A.e τ a) := ⟨_, rfl⟩
  rw [← hy] at hw he
  conv_lhs => rw [he]
  funext k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, col]
  rw [Finset.sum_eq_single a]
  · rw [hw a]
    ring
  · intro b _ hb
    rw [hw b, hzero b hb]
    ring
  · simp
end ReciprocityTheory.ChartRestriction.G.PullbackSections
