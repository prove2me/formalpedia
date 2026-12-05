-- Prove2me | solution 1 for GlobalTheory.MultHol.mulSingle_mem_UG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:20.198336+00:00
-- url     : https://prove2.me/submissions/d544ff5e-038d-4639-97c6-d657fd8eec49

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_d5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeOfSmoothBorelKilledStatement
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_0c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameBorelActsExtremalVectorByWeightStatement
import Definitions.hex_38.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapComplexRightDerivativeEqStatement
import Definitions.hex_be.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicType
import Theorems.hex_2c.hex_66.Thm_GlobalTheory_MultHol_one_mem_UG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MultHol
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Hm : ι → Mt n}
omit [Fintype ι]
theorem solution (τ : ι) {g : Mt n} (hg : g ∈ Formalism.QuantumDeterminants.UH (Hm τ)) :
    (Pi.mulSingle τ g : ι → Mt n) ∈ UG Hm := by
  exact fun ρ => by
    by_cases h : ρ = τ
    · subst h; simpa using hg
    · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem_UG (Hm := Hm) ρ
