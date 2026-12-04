-- Prove2me | solution 1 for GlobalTheory.LocWeil.PlaceIdem.eFin_mul_eFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:24.595987+00:00
-- url     : https://prove2.me/submissions/bc92fcd7-dcd6-46ea-a74b-f66ebd7d6e32

import Mathlib
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_LocWeil_PlaceIdem_evalV_single_ne
import Theorems.hex_ba.hex_63.Thm_GlobalTheory_LocWeil_PlaceIdem_af_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LocWeil
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocWeil GlobalTheory.LocWeil.PlaceIdem
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.LocWeil.PlaceIdem
theorem _root_.solution {u v : HeightOneSpectrum (𝓞 F)} (h : u ≠ v) : eFin F u * eFin F v = 0 := by
  refine Prod.ext (mul_zero _) ?_
  change singleV F u 1 * singleV F v 1 = 0
  refine af_ext F fun w => ?_
  rw [map_mul, map_zero]
  by_cases hw : w = u
  · subst hw
    rw [evalV_single_ne F h, mul_zero]
  · rw [evalV_single_ne F hw, zero_mul]
end GlobalTheory.LocWeil.PlaceIdem
