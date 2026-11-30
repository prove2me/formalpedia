-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.om_dLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:01:46.204437+00:00
-- url     : https://prove2.me/submissions/173231e0-cb6c-4867-9f00-c6102f838bbd

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Theorems.hex_3a.hex_a3.Thm_GlobalTheory_OrientedHeis_eq_zero_of_lintegral_eq_zero
import Theorems.hex_7d.hex_66.Thm_GlobalTheory_OrientedHeis_lintegral_eq_zero_of_approx
import Theorems.hex_5c.hex_b8.Thm_GlobalTheory_OrientedHeis_theta_norm_periodic
import Theorems.hex_b8.hex_58.Thm_GlobalTheory_OrientedHeis_quotient_bound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_OrientedHeis_theta_dLine
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_OrientedHeis_theta_heisO_real
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_c7.hex_00.Thm_GlobalTheory_OrientedHeis_theta_sub
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.FockCompare
open scoped TensorProduct ContDiff Topology Pointwise
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.OrientedHeis
theorem _root_.solution (hom : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ) (g : GA D S) (h : GA D T)
    {L L' : ℝ →+ WO S T} (hL : IsRealDir T S L) (hL' : IsRealDir T S L') (hLL : ∀ t, L' t = actO S T g h (L t))
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) :
    om (g, h) (dLine ψ S T L f) = dLine ψ S T L' (om (g, h) f) := by
  have hψ := hom.std
  obtain ⟨i1, i2, i3, i4, i5, K, hK, hc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  haveI : BorelSpace (WA T S) := ⟨rfl⟩
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕, h1⟩, -⟩ := GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WA T S) (ratL T S) K hK hc
  haveI : Countable (ratL T S) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have hf' := hom.om_pres (g, h) f hf
  have hδ := theta_sub (theta_dLine hθ hψ hL' hf') (hom.om_pres (g, h) _ (theta_dLine hθ hψ hL hf))
  obtain ⟨C, hC⟩ := quotient_bound hθ hψ hL hf
  obtain ⟨C', hC'⟩ := quotient_bound hθ hψ hL' hf'
  refine (sub_eq_zero.1 (eq_zero_of_lintegral_eq_zero (G := WA T S) (ratL T S) μ 𝓕 h𝓕 _ hδ.cont
    (theta_norm_periodic hψ hδ) ?_)).symm
  refine lintegral_eq_zero_of_approx (μ.restrict 𝓕) (by rw [Measure.restrict_apply_univ, h1]) _ C C' fun t ht => ?_
  have hr := theta_sub (theta_smul (t : ℂ)⁻¹ (theta_sub (theta_heisO_real hθ hψ (hL.2 t) hf) hf))
    (theta_dLine hθ hψ hL hf)
  refine ⟨_, _, _, ?_, hom.om_unit μ 𝓕 hμ h𝓕 (g, h) _ hr, hC t ht, hC' t ht⟩
  rw [map_sub, map_smul, map_sub, hom.om_heis g h _ f hf, hLL]
  abel
end GlobalTheory.OrientedHeis
