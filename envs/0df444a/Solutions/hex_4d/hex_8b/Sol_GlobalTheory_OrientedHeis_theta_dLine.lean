-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.theta_dLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:38.33491+00:00
-- url     : https://prove2.me/submissions/28e3c97c-82c8-42fb-a038-2c8559b67697

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_9c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmooth
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Theorems.hex_37.hex_92.Thm_GlobalTheory_OrientedHeis_heisO_quasi
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_OrientedHeis_heisO_comm_fin_real
import Theorems.hex_88.hex_25.Thm_GlobalTheory_OrientedHeis_continuous_of_level
import Theorems.hex_19.hex_43.Thm_GlobalTheory_OrientedHeis_theta_sm
import Theorems.hex_ff.hex_eb.Thm_GlobalTheory_OrientedHeis_dLine_eq_hD
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_FockCompare_hD_formula_smooth
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart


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
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.OrientedHeis
theorem _root_.solution (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) {L : ℝ →+ WO S T} (hL : IsRealDir T S L)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (dLine ψ S T L f) := by
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  have hsm := (hD_formula_smooth _ _ (iotaW σ T S) (piW θ T S) (omO S T) (h.pi_iota T S) f (theta_sm h hf)
    (piW θ T S (L 1))).2
  rw [← dLine_eq_hD h hψ hL] at hsm
  have hlev : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u (dLine ψ S T L f) = dLine ψ S T L f := by
    obtain ⟨U, hU, hl⟩ := hf.level
    refine ⟨U, hU, fun u hu h0 => ?_⟩
    funext w
    have : (fun t => heisO ψ S T (L t) f w) = fun t => heisO ψ S T u (heisO ψ S T (L t) f) w := by
      funext t; rw [heisO_comm_fin_real h0 (hL.2 t) (hl u hu h0)]
    conv_rhs => unfold dLine; rw [this]
    unfold dLine
    rw [heisO, ← deriv_const_mul_field]
    rfl
  refine ⟨fun γ w => ?_, hlev, continuous_of_level h hψ.1.1 _ hlev hsm,
    ((smooth_iff_sm_and_real_lines D θ σ h T S).1 _).2 hsm⟩
  unfold dLine
  rw [← deriv_const_mul_field]
  congr 1
  funext t
  exact heisO_quasi (L t) f hf.quasi γ w
end GlobalTheory.OrientedHeis
