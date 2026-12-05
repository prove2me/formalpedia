-- Prove2me | solution 1 for GlobalTheory.SobLoc.foldr_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:47.923302+00:00
-- url     : https://prove2.me/submissions/f16d2908-64ad-405d-9c48-8bd126bcf41e

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
open scoped Classical
variable {D : D7}
theorem solution {θ : InfFam D} {V : HSp D} {ψ : GA D V → ℂ} {k : GA D V} (hk : k ∈ GfC V)
    (h : ∀ g, ψ (g * k) = ψ g) (l : List (D.what₂.Tau × Mt V.rank)) :
    ∀ g, (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) (g * k) = (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) g := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    intro g
    simp only [List.foldr_cons, Rder]
    congr 1
    funext t
    rw [mul_assoc, ← GlobalTheory.PointAtPlaceHom.comm_of_mem V (a := oneP θ V p.1 p.2 t)
      (GlobalTheory.PointAtPlaceHom.atTau_mem V _ _) hk, ← mul_assoc, ih]
