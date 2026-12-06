-- Prove2me | solution 1 for GlobalTheory.LocCompSplit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:41.379677+00:00
-- url     : https://prove2.me/submissions/a23df4ed-5e32-429e-aaca-5811749dd9b7

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplEquiv
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompletionEquivUnique
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
import Definitions.hex_1a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfSupportedAtSplit
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteOfLocEqOne
import Definitions.hex_1e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongOfLoc
import Definitions.hex_f1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceProjMemIntegersOfIntegral
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongInvMul
import Definitions.hex_5f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactOpenCongr
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongruenceLeOpenSubgroupGL
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedNatCastAdicCompletionLeOne
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfLevel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_LocCompSplit_exists_isLocS
import Theorems.hex_14.hex_4e.Thm_GlobalTheory_LocCompSplit_isLocS_unique
import Theorems.hex_2b.hex_15.Thm_GlobalTheory_SplitPlaceExt_eq_of_w_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LocCompSplit
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π : NG.AutRep L n) (s : SplitPlace L),
    ∃ σ, IsLocS π.S s σ ∧ ∀ (π' : NG.AutRep L n) (s' : SplitPlace L) (h : s'.w = s.w) σ', π.Iso π' →
      IsLocS π'.S s' σ' → HEq σ'.cl σ.cl := by
  intro L _ _ _ n π s
  obtain ⟨σ, hσ⟩ := exists_isLocS π s
  refine ⟨σ, hσ, fun π' s' h σ' hπ hσ' => ?_⟩
  obtain rfl := GlobalTheory.SplitPlaceExt.eq_of_w_eq L s s' h
  exact heq_of_eq (isLocS_unique π π' s' σ σ' hπ hσ hσ')
end GlobalTheory.LocCompSplit
