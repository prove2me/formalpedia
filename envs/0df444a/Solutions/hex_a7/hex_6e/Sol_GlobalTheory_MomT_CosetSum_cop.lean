-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.cop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:07.302559+00:00
-- url     : https://prove2.me/submissions/d3150981-5c7b-4440-aeb6-d68885ce1aaa

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_d9.hex_5b.Thm_GlobalTheory_MomT_CosetSum_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {E : Type} [Field E] [NumberField E] {H : Type} [AddCommGroup H] [Module E H] [Module (𝓞 E) H]
  [IsScalarTower (𝓞 E) E H]
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution (L : Submodule (𝓞 E) H) {r s : 𝓞 E} (h : IsCoprime r s) {y : H} (h1 : (r : E) • y ∈ L) (h2 : (s : E) • y ∈ L) :
    y ∈ L := by
  obtain ⟨u, v, huv⟩ := h
  have h0 : (u : E) * r + v * s = 1 := by exact_mod_cast congrArg (fun x : 𝓞 E => (x : E)) huv
  have : y = (u : E) • ((r : E) • y) + (v : E) • ((s : E) • y) := by
    rw [smul_smul, smul_smul, ← add_smul, h0, one_smul]
  rw [this]; exact add_mem (sm L u h1 rfl) (sm L v h2 rfl)
end GlobalTheory.MomT.CosetSum
