-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.length_localized_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:27.583783+00:00
-- url     : https://prove2.me/submissions/820b8547-7a3d-4a94-8509-cf9214f03f27

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_14.Thm_Formalism_LatticeIndexTer_LatticeIndexLength_length_quot_ne_top
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {R : Type} [CommRing R] [IsDedekindDomain R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {Q : Type} [AddCommGroup Q] [Module R Q] [Module.Finite R Q] (d : R) (hd : d ≠ 0)
    (h : ∀ x : Q, d • x = 0) :
    Module.length (Localization.AtPrime v.asIdeal) (LocalizedModule v.asIdeal.primeCompl Q) ≠ ⊤ := by
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _
  have h1 := Formalism.LatticeIndexTer.LatticeIndexLength.length_quot_ne_top (O := Localization.AtPrime v.asIdeal)
    (M := LocalizedModule v.asIdeal.primeCompl Q) (algebraMap R _ d)
    (by rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]; exact hd) ⊥ (fun m => by
      induction m using LocalizedModule.induction_on with
      | _ m s =>
        rw [algebraMap_smul, LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk]
        exact Submodule.zero_mem _)
  rwa [(Submodule.quotEquivOfEqBot ⊥ rfl).length_eq] at h1
end Formalism.MainNotions.Gaps.EtaleWeightGaps
