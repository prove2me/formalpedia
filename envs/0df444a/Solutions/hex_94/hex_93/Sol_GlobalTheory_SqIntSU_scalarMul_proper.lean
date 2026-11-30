-- Prove2me | solution 1 for GlobalTheory.SqIntSU.scalarMul_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:21.270055+00:00
-- url     : https://prove2.me/submissions/9f13b8cc-f3b6-4e64-8081-500d5fdc17bf

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Theorems.hex_a6.hex_fc.Thm_GlobalTheory_SqIntSU_continuous_unitScalar
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_SqIntSU_continuous_scalarMul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
variable {n : ℕ}
attribute [local instance] circleBorelMS
attribute [local instance] circleBorelSpace
variable (ε : Fin n → Bool)
attribute [local instance] locallyCompact_special
attribute [local instance] secondCountable_special
attribute [local instance] sigmaCompact_special
namespace GlobalTheory.SqIntSU
theorem _root_.solution : Filter.Tendsto (scalarMul ε) (Filter.cocompact _) (Filter.cocompact _) := by
  refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun C hC => ?_
  refine ⟨scalarMul ε ⁻¹' C, ?_, fun x hx => hx⟩
  let W : Set (UJ ε) := (fun p : Circle × UJ ε => (unitScalar ε p.1)⁻¹ * p.2) '' (Set.univ ×ˢ C)
  have hW : IsCompact W := (isCompact_univ.prod hC).image
    (((continuous_unitScalar ε).comp continuous_fst).inv.mul continuous_snd)
  have hT : IsCompact ((Subtype.val : SUJ ε → UJ ε) ⁻¹' W) :=
    (isClosed_special ε).isClosedEmbedding_subtypeVal.isCompact_preimage hW
  refine (isCompact_univ.prod hT).of_isClosed_subset (hC.isClosed.preimage (continuous_scalarMul ε)) ?_
  rintro ⟨z, g⟩ hzg
  refine ⟨trivial, ⟨(z, scalarMul ε (z, g)), ⟨trivial, hzg⟩, ?_⟩⟩
  show (unitScalar ε z)⁻¹ * (unitScalar ε z * (g : UJ ε)) = g
  exact inv_mul_cancel_left _ _
end GlobalTheory.SqIntSU
