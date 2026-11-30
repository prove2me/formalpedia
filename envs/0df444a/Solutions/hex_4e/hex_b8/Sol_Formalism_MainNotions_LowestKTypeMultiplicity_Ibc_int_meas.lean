-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.Ibc_int_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:53:51.257995+00:00
-- url     : https://prove2.me/submissions/b6552e11-9ac4-483c-a67e-aaed96b92b4e

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_6b.hex_9d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_generic_quadruples
import Theorems.hex_d3.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isOpen_Om
import Theorems.hex_ff.hex_38.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Ibc_cont
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wq]
open Classical
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) {π : Mx k r → (Wp →L[ℂ] Wp)}
    {π' : Mx k r → (Wq →L[ℂ] Wq)} {F : Mx k r → (Wq →L[ℂ] Wp)} (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hsec : IsSection k r z z' μsec) (hπ : ContinuousOn π (UWset k r z))
    (hπ' : ContinuousOn π' (UWset k r z')) (hF : ContinuousOn F (UH (Hpk k r))) (μ : Measure (Q4 k r)) [SFinite μ] :
    StronglyMeasurable (fun p : (Fin r → ℂ) × ℂ =>
      ∫ q, (Om z z' ×ˢ S4 z z').piecewise (Ibc z z' c π π' F μsec) 0 (p, q) ∂μ) := by
  have hset : MeasurableSet (Om (k := k) (r := r) z z' ×ˢ S4 (k := k) (r := r) z z') :=
    (isOpen_Om z z').measurableSet.prod (isClosed_generic_quadruples z z').measurableSet
  have hIt : StronglyMeasurable ((Om z z' ×ˢ S4 z z').piecewise (Ibc z z' c π π' F μsec) 0) := by
    let _ : MeasurableSpace (Wq →L[ℂ] Wp) := borel _
    have : BorelSpace (Wq →L[ℂ] Wp) := ⟨rfl⟩
    have : ProperSpace (Wq →L[ℂ] Wp) := FiniteDimensional.proper ℂ _
    exact (ContinuousOn.measurable_piecewise (Ibc_cont z z' c μsec hsec hπ hπ' hF) continuousOn_const
      hset).stronglyMeasurable
  exact hIt.integral_prod_right'
end Formalism.MainNotions.LowestKTypeMultiplicity
