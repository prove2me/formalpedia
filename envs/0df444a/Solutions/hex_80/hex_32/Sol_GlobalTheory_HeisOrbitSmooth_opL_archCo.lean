-- Prove2me | solution 1 for GlobalTheory.HeisOrbitSmooth.opL_archCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:31.811319+00:00
-- url     : https://prove2.me/submissions/5331739b-2a2e-4247-a677-e29f21d0229c

import Mathlib
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOrbitCoefficientSmooth
import Theorems.hex_c7.hex_42.Thm_GlobalTheory_HeisOrbitSmooth_lift_archCo
import Theorems.hex_c1.hex_34.Thm_GlobalTheory_HeisOrbitSmooth_opL_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory.HeisOrbit
noncomputable section
open GlobalTheory GlobalTheory.HeisOrbitSmooth
open scoped ContDiff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
local notation "Vs" κ => (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)
namespace GlobalTheory.HeisOrbitSmooth
theorem _root_.solution (M : Model σ X W) (g : Matrix (Fin d) (Fin d) (AE F E)) {x : Matrix (Fin n) (Fin d) (AE F E)}
    (hx : At (evI F) x) : opL M g (GlobalTheory.HeisOrbit.archCo M.co x) = GlobalTheory.HeisOrbit.archCo M.co (x * gᵀ) := by
  rw [opL_apply, lift_archCo M.co hx]
end GlobalTheory.HeisOrbitSmooth
