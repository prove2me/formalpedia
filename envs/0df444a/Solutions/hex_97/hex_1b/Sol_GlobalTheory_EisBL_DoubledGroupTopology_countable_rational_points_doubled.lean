-- Prove2me | solution 1 for GlobalTheory.EisBL.DoubledGroupTopology.countable_rational_points_doubled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:26.350747+00:00
-- url     : https://prove2.me/submissions/d1c0e880-3fd6-4adb-8c05-4c9a1467dccd

import Definitions.hex_2a.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscrete
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory GlobalTheory.EisBL GlobalTheory.EisBL.DoubledGroupTopology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.EisBL.DoubledGroupTopology
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (Y : Spc F E n) : Countable (rat2 σ Y) := by
  haveI : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := E)
  haveI : Countable (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :=
    inferInstanceAs (Countable (Fin n ⊕ Fin n → Fin n ⊕ Fin n → E))
  haveI : Countable (GL (Fin n ⊕ Fin n) E) := Function.Injective.countable (fun a b h => Units.ext h)
  have hr : (Set.range (Matrix.GeneralLinearGroup.map (n := Fin n ⊕ Fin n) (inclR (F := F) (E := E) (AF F)))).Countable :=
    Set.countable_range _
  haveI := hr.to_subtype
  refine Function.Injective.countable (f := fun x : rat2 σ Y =>
    (⟨(x.1 : GL (Fin n ⊕ Fin n) (AE F E)), x.2⟩ : Set.range (Matrix.GeneralLinearGroup.map (n := Fin n ⊕ Fin n) (inclR (F := F) (E := E) (AF F))))) ?_
  intro a b h
  exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
end GlobalTheory.EisBL.DoubledGroupTopology
