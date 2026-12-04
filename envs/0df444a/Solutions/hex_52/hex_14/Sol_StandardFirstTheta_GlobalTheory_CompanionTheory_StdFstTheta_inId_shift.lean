-- Prove2me | solution 1 for StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta.inId_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:51.405489+00:00
-- url     : https://prove2.me/submissions/ae0635ad-83e2-40ec-8b8a-669b5311b011

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Theorems.hex_33.hex_5c.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_hom_natCast
import Theorems.hex_02.hex_7e.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_coe_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open StandardFirstTheta
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open StandardFirstTheta.GlobalTheory StandardFirstTheta.GlobalTheory.CompanionTheory StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} {n : ℕ} (hn : ((n : ℕ) : 𝓞 D.host.E) ∈ I) {z z' w : EAf D} (hw : w ∈ OO)
    (h : z' = z + n * w) (hz : InId I z) : InId I z' := by
  obtain ⟨h1, h2⟩ := hz
  have h3 : z' ∈ OO := by
    rw [h]
    exact add_mem h1 (mul_mem (natCast_mem _ _) hw)
  refine ⟨h3, ?_⟩
  have e : (⟨z', h3⟩ : OO) = ⟨z, h1⟩ + oToS D.host.F D.host.E (n : 𝓞 D.host.E) * ⟨w, hw⟩ := Subtype.ext (by
    rw [hom_natCast]
    change z' = z + (((n : OO)) : EAf D) * w
    rw [coe_nat]
    exact h)
  rw [e]
  exact add_mem h2 (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hn))
end StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
