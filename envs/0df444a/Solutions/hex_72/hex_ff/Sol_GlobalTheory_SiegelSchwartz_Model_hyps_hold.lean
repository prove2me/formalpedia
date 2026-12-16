-- Prove2me | solution 1 for GlobalTheory.SiegelSchwartz.Model.hyps_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:01:12.00263+00:00
-- url     : https://prove2.me/submissions/cc66ce0f-8947-45bb-86d3-1d75a6b1d84f

import Mathlib
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_ThetaFacts_std
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SchwartzBruhatMixedFamilies_MixExpansion_std
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_SiegelFormula_Model_data_exist
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_52.hex_d2.Thm_GlobalTheory_StdUnn_Inhab_hyps_satisfiable
import Theorems.hex_16.hex_49.Thm_GlobalTheory_StdUnn_Inhab_weil_exists
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_StdUnn_shift_char_realPar
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_weilRepresentationUnitaryPair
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelSchwartz GlobalTheory.SiegelSchwartz.Model
open GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}
namespace GlobalTheory.SiegelSchwartz.Model
theorem _root_.solution (D : D7) (n : ℕ) (V : HSp D) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (θ : InfFam D) (μ : Measure (Mx D V.rank n))
      (𝓕 : Set (Mx D V.rank n)) (ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)) (ν : Measure (GA D V))
      (Φ : schwartzA θ V.rank n), IsCharAF D.host.F ψ ∧ IsHeckeChar D χ ∧ ResEta D χ V.rank ∧ IsInfFam θ ∧
        IsCovolOne (ratMx D V.rank n) μ 𝓕 ∧ IsWeilSch ψ χ θ V μ ω ∧ ν.IsHaarMeasure ∧ Φ.1 0 ≠ 0 := by
  obtain ⟨ν, ψ, χ, omh, -, -, -, hν, hω, -, -, -⟩ :=
    GlobalTheory.SiegelFormula.Model.data_exist GlobalTheory.weilRepresentationUnitaryPair V V
  obtain ⟨θ, hθ⟩ := hω.std.2.1
  have hxi : D.host.xi0 ≠ 0 := GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D
  obtain ⟨lam, hlam, hψ, -⟩ := shift_char_realPar D ψ hω.std θ hθ D.host.xi0 ⟨hxi, GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg D⟩
  have hl : lam ≠ 0 := fun h => by
    rw [h, map_zero] at hlam
    exact div_ne_zero (neg_ne_zero.2 hxi) hxi hlam.symm
  obtain ⟨μ, 𝓕, hμ⟩ := GlobalTheory.MixModel.exists_isCovolOne D V.rank n
  obtain ⟨ω, hW⟩ := Inhab.weil_exists D n V ψ hω.std lam hl χ hω.hecT hω.resT θ hθ μ 𝓕 hμ
  have hc : ∀ τ, ∃ s, IsCartanInv (gramAt D V τ) s := fun τ =>
    GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv (GlobalTheory.SmoothForms.RealPts.gramAt_herm V τ)
      (GlobalTheory.SmoothForms.RealPts.gramAt_unit V τ)
  choose s hs using hc
  obtain ⟨U, h1, h2, h3⟩ := Inhab.hyps_satisfiable.2.2.2.2 D V.rank n
  obtain ⟨Φ, -, -, hΦ⟩ := Inhab.hyps_satisfiable.2.2.2.1 D n V θ (fun _ => 1) (fun _ => one_ne_zero) s hs U h1 h2 h3
  exact ⟨_, χ, θ, μ, 𝓕, ω, ν, Φ, hψ, hω.hecT, hω.resT, hθ, hμ, hW, hν, hΦ⟩
end GlobalTheory.SiegelSchwartz.Model
