-- Prove2me | solution 1 for GlobalTheory.AlgWtF.DDHw.coef_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:00.588203+00:00
-- url     : https://prove2.me/submissions/1988eff6-c1dc-470f-8725-85c8ab597a24

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Theorems.hex_a2.hex_b0.Thm_GlobalTheory_AlgWtF_DDHw_univ_map
import Theorems.hex_72.hex_32.Thm_GlobalTheory_AlgWtF_DDHw_cf_eval
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]
namespace GlobalTheory.AlgWtF.DDHw
theorem _root_.solution (lam : ι → DomWeight n) (M : ι → Matrix (Fin n) (Fin n) K) (i j : VVIdx lam) :
    eval (fun y : ι × Fin n × Fin n => M y.1 y.2.1 y.2.2) (coef lam i j) =
      coord lam i (Formalism.GradedWeylDivisibility.blockAct K (fun τ => (M τ)ᵀ) (bVVfun K lam j)) := by
  rw [coef, cf_eval, univ_map]
end GlobalTheory.AlgWtF.DDHw
