-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___shear_ebc8b63128f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:26:40.274286+00:00
-- url     : https://prove2.me/submissions/ebcdda7e-80fc-444c-a154-e81ff21fd5fe

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
import Theorems.hex_a7.hex_62.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_shearK_self
import Theorems.hex_cc.hex_f8.Thm_P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad___sig_da3c4e3e2b94
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {K W : Type} [CommRing K] [Fintype W] [DecidableEq W] {n M : ℕ}
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
theorem _root_.solution (κ : K ≃+* (W → ℂ)) (w v : W) (a : Fin n) (t : Fin n → ℂ)
    (X : Fin n → Fin M → K) (i : Fin M) :
    κ (shearK a (sig κ w a t) X a i) v = κ (X a i) v +
      ∑ b, (if b = a then 0 else if v = w then t b else 0) * κ (X b i) v := by
  rw [shearK_self, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, Pi.mul_apply, κ_sig]
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
