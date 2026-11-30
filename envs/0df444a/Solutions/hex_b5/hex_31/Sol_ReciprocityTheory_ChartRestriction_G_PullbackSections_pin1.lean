-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.pin1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:00.384637+00:00
-- url     : https://prove2.me/submissions/6f4ad118-0dd7-4f94-93f1-c971b733058c

import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf
import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_conj
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_b0.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Lmap_apply
import Theorems.hex_4f.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_e_mul
import Theorems.hex_f0.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_fibE_val
import Theorems.hex_96.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_inv_coord
import Theorems.hex_90.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_letT_e
import Theorems.hex_66.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_perFr_conj
import Theorems.hex_e5.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_perFr_self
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
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hx : (U.X k).IsOrtho x.1) (a' : (W.F.Di (W.ik k)).La) :
    A.φ ((W.φ k a' : (U.X k).Λ) : Fin r → E) = Lmap hU hσ W A (star (W.Pm a')) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin r → E, v = ((W.φ k a' : (U.X k).Λ) : Fin r → E) := ⟨_, rfl⟩
  rw [← hv]
  have hdet : ∀ τ : (U.X k).Ψ, (mat x.1 τ).det ≠ 0 := fun τ => (x.2 τ).1
  have hrel : ∀ ρ : E →+* ℂ, relab c σ ((relabE c σ).symm (conjEmb ρ)) = conjEmb ρ :=
    fun ρ => (relabE c σ).apply_symm_apply _
  ext ⟨ρ, a⟩
  rw [Lmap_apply, Pi.star_apply, W.pm_eq, letT_e, ← hv]
  simp only [hrel]
  rw [fibE_val]
  by_cases h : ρ ∈ (U.X k).Ψ
  · rw [if_pos h]
    have ha := index_lt_signature_of_mem hU A h a
    rw [perFr_conj (U.X k) x.1 v h _ (by omega)]
    have e1 := A.coord_pos ⟨ρ, h⟩ a v
    refine e1.trans ?_
    rw [e_mul A hx hdet]
    rw [ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs.hermC_smul_right, wt, dif_pos h, star_def,
      ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs.hermC_conj ρ (U.X k).Gm (U.X k).Gm_herm]
    have hidx : (⟨(U.X k).p0 - 1 - ((U.X k).p0 - 1 - (a : ℕ)), by have := (U.X k).p0_le; omega⟩ : Fin r) =
        Fin.castLE (by rw [A.dim_pos ⟨ρ, h⟩]; exact (U.X k).p0_le) a := Fin.ext (by simp; omega)
    rw [hidx]
    have hcast : ∀ (h1 : A.T.dim ρ ≤ r), Fin.castLE h1 a = ⟨a, lt_of_lt_of_le a.2 h1⟩ := fun _ => rfl
    simp only [yf, hcast]
    ring
  · rw [if_neg h]
    obtain ⟨τ, rfl⟩ : ∃ τ, conjEmb τ = ρ := ⟨conjEmb ρ, conjEmb_conjEmb ρ⟩
    have hτ : conjEmb (conjEmb τ) ∈ (U.X k).Ψ := (conj_mem_iff _).mpr h
    have hτ' : τ ∈ (U.X k).Ψ := by rwa [conjEmb_conjEmb] at hτ
    have ha := index_lt_complementSignature_of_not_mem hU A h a
    have hp := (U.X k).p0_le
    rw [perFr_self (U.X k) x.1 v hτ a (by omega), inv_coord (U.X k) x.1 hx _ (hdet _) (Data.emb _ v), wt, dif_neg h]
    have hsub : (⟨conjEmb (conjEmb τ), hτ⟩ : (U.X k).Ψ) = ⟨τ, hτ'⟩ := Subtype.ext (conjEmb_conjEmb τ)
    simp only [hsub]
    rw [conjEmb_conjEmb]
    have e1 := A.coord_neg ⟨τ, hτ'⟩ a v
    refine e1.trans ?_
    rw [e_mul A hx hdet, ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs.hermC_smul_right]
    have hs : (sgn (U.X k).p0 ((U.X k).p0 + (a : ℕ)) : ℂ) = -1 := by
      unfold sgn
      rw [if_neg (by omega)]
      norm_num
    simp only [yf, star_def, map_neg, map_mul, Complex.conj_conj, hs, map_one]
    ring
end ReciprocityTheory.ChartRestriction.G.PullbackSections
