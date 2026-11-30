-- Prove2me | solution 1 for P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:22.057367+00:00
-- url     : https://prove2.me/submissions/740d340b-42d9-46a0-9d09-5f0563864eae

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_ff.Thm_GlobalTheory_SSRank_ss_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution {U : Type} [AddCommGroup U] [Module k U] (σ : Representation k Γ V) (τ : Representation k Γ U)
    (hσ : IsSemisimpleModule (MonoidAlgebra k Γ) σ.asModule)
    (hτ : IsSemisimpleModule (MonoidAlgebra k Γ) τ.asModule) :
    IsSemisimpleModule (MonoidAlgebra k Γ) (σ.prod τ).asModule := by
  have := GlobalTheory.SSRank.ss_prod (R := MonoidAlgebra k Γ) (M := σ.asModule) (N := τ.asModule)
  exact IsSemisimpleModule.congr (GlobalTheory.SSRank.prodEquiv σ τ)
end GlobalTheory.CharFlag
