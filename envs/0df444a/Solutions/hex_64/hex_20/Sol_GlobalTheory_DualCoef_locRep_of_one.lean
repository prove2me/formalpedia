-- Prove2me | solution 1 for GlobalTheory.DualCoef.locRep_of_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:12:04.997954+00:00
-- url     : https://prove2.me/submissions/d7b07f8f-8b32-40e5-9098-7ec621f6d6d9

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPos
import Theorems.hex_8e.hex_b5.Thm_GlobalTheory_DualCoef_coe_locRep
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualCoef
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.DualCoef
theorem _root_.solution (hθ : IsInfFam θ) (M : DSModel V S) (τ : D.what₂.Tau) (hs : M.sm τ = ⊤) {h : GA D V}
    (hh : infMat D.sp.cm.sig V.gram (θ τ) h = 1) : locRep hθ M τ hs h = LinearMap.id := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_locRep, hh, rep_one, one_apply_eq_self, LinearMap.id_apply]
end GlobalTheory.DualCoef
