-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.iter_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:45:35.439006+00:00
-- url     : https://prove2.me/submissions/c2dbbebd-c9dc-42a6-bfad-84503abdcc6b

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Grow_ModGrowth_of_le
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem _root_.solution (b : E → ℂ) (hb : ContDiff ℝ ∞ b) (z : ℂ) (k n : ℕ) (u : E) :
    iteratedFDeriv ℝ n (fun v => z * b (sc E k v)) u =
      z • (iteratedFDeriv ℝ n b (sc E k u)).compContinuousLinearMap fun _ => sc E k := by
  have h1 : ContDiff ℝ ∞ (b ∘ sc E k) := hb.comp (sc E k).contDiff
  have e : (fun v => z * b (sc E k v)) = z • (b ∘ sc E k) := rfl
  rw [e, iteratedFDeriv_const_smul_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top)),
    (sc E k).iteratedFDeriv_comp_right hb u (by exact_mod_cast le_top)]
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
