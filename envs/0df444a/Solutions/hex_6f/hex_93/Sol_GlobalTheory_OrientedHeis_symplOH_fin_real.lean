-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.symplOH_fin_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:04:28.393131+00:00
-- url     : https://prove2.me/submissions/842c84b5-8446-47e3-a59f-4c20a0fcb388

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
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_OrientedHeis_snd_symplO
import Theorems.hex_50.hex_df.Thm_GlobalTheory_OrientedHeis_fst_symplO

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
theorem _root_.solution {u x : WO S T} (hu : u.map (infPart D) = 0) (hx : x.map (finPart D) = 0) :
    symplOH S T u x = 0 ∧ symplOH S T x u = 0 := by
  have h1 : symplO S T u x = 0 := Prod.ext (fst_symplO (Or.inl hu)) (snd_symplO (Or.inr hx))
  have h2 : symplO S T x u = 0 := Prod.ext (fst_symplO (Or.inr hu)) (snd_symplO (Or.inl hx))
  unfold symplOH
  rw [h1, h2, mul_zero]
  exact ⟨rfl, rfl⟩
end GlobalTheory.OrientedHeis
