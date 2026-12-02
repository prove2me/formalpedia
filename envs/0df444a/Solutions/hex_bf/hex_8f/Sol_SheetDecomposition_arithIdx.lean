-- Prove2me | solution 1 for SheetDecomposition.arithIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:29:26.856084+00:00
-- url     : https://prove2.me/submissions/f5045147-d2cd-49cc-b778-0588ac4248c3

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_99.hex_de.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIndexEq
import Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
import Theorems.hex_37.hex_2a.Thm_SheetDecomposition_sig_of_sgI
import Theorems.hex_fa.hex_cd.Thm_SheetDecomposition_isotropic_of_sig
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_19.hex_84.Thm_GlobalTheory_QNorm_landherr_and_landherrSt
import Theorems.hex_f1.hex_8b.Thm_GlobalTheory_T_hasse_norm_theorem_quadratic_extension
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_selfDual_lattices_one_genus
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_5c.hex_42.Thm_PositivityTheory_EqVol_dualTransport
import Theorems.hex_48.hex_75.Thm_PositivityTheory_EqVol_levelFacts
import Theorems.hex_9e.hex_67.Thm_PositivityTheory_EqVol_levelIndexEq
import Theorems.hex_a2.hex_8e.Thm_PositivityTheory_EqVol_localToAdelic
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace SheetDecomposition
theorem _root_.solution : ArithIdx := by
  intro E _ _ _ _ Ψ j j' s G G' L L' ξ 𝔞 hΨ hj hj' hr hG hG' hd hd' hs hs' hL hL' hξ hc hS hS' h𝔞 hN
  have t : ∀ u ∈ Set.range s, ∃ Q : Matrix (Fin (j + j')) (Fin (j + j')) ℂ, Q.det ≠ 0 ∧
      ReciprocityTheory.ChartRestriction.G.FD.gram u G Q = Matrix.diagonal fun a : Fin (j + j') => ((sgn j (a : ℕ) : ℝ) : ℂ) := by
    rintro _ ⟨τ, rfl⟩
    exact (hs τ).elim fun A => sig_of_sgI _ _ A
  have t' : ∀ u ∈ Set.range s, ∃ Q : Matrix (Fin (j + j')) (Fin (j + j')) ℂ, Q.det ≠ 0 ∧
      ReciprocityTheory.ChartRestriction.G.FD.gram u G' Q = Matrix.diagonal fun a : Fin (j + j') => ((sgn j (a : ℕ) : ℝ) : ℂ) := by
    rintro _ ⟨τ, rfl⟩
    exact (hs' τ).elim fun A => sig_of_sgI _ _ A
  obtain ⟨P, hP, hPG⟩ := (GlobalTheory.selfDual_lattices_one_genus hG hG' hd hd' hL hL' (Or.inr ⟨ξ, hξ, hc, hS, hS'⟩)).2.2
    GlobalTheory.QNorm.landherr_and_landherrSt.1 GlobalTheory.T.hasse_norm_theorem_quadratic_extension (Set.range s) hΨ fun u hu => ⟨j, t u hu, t' u hu⟩
  let a : GL (Fin (j + j')) E := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
  have ha : (a : Matrix (Fin (j + j')) (Fin (j + j')) E)ᵀ * G *
      (a : Matrix (Fin (j + j')) (Fin (j + j')) E).map (ccH E) = G' := hPG.symm
  obtain ⟨aL', haL', hmap, -, t2⟩ := dualTransport E _ G G' a L' ha hL'
  have hg := localToAdelic E _ G L aL' hL haL'
    ((GlobalTheory.selfDual_lattices_one_genus hG hG hd hd haL' hL (Or.inr ⟨ξ, hξ, hc, t2 ξ hS', hS⟩)).2.1 rfl)
  have hI : IsIsotropicHermitianSetting (IsCMField.complexConj E) G := by
    refine ⟨Algebra.IsQuadraticExtension.finrank_eq_two _ _, IsCMField.complexConj_ne_one E, ?_, isUnit_iff_ne_zero.2 hd,
      isotropic_of_sig G hG hd _ hΨ t hr hj (by omega)⟩
    ext i k
    exact (hG i k).symm
  have e : conjBy a (levelGrp (ccH E) G' L' 𝔞) = levelGrp (ccH E) G aL' 𝔞 :=
    (levelFacts _ E _ (IsCMField.complexConj E) G' L' 𝔞 hL' (isUnit_iff_ne_zero.2 hd')).2 G a aL' ha hmap
  refine ⟨a, ha, ?_, ?_⟩
  · rw [e]
    exact inf_le_left
  · rw [e]
    exact levelIndexEq _ E _ _ G L aL' 𝔞 hI hL haL' h𝔞 hN hg
end SheetDecomposition
