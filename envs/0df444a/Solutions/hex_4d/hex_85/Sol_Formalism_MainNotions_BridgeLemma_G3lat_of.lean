-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.G3lat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:01.686118+00:00
-- url     : https://prove2.me/submissions/c328212a-99b7-4bde-9468-54b19e841913

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_51.hex_81.Thm_Formalism_MainNotions_BridgeLemma_laIsPeriod_of
import Theorems.hex_2a.hex_60.Thm_Formalism_MainNotions_LocalModelPeriodLattices_period_lattice_bounds_of_known


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (hd : ∀ p, IsDiffGen δ p) (ν s : ℕ) :
    (∀ t, t ∈ La M δ ν s ↔ t ∈ gdd (D := D) 1 ν ∧ t - (-1) ^ s * D.conjF t ∈ gdd (D := D) 2 ν) ∧
    (∀ t ∈ gdd (D := D) 2 ν, t ∈ La M δ ν s) ∧
    (∀ l ∈ dualPsiG (D := D) (La M δ ν s), l ∈ gdd (D := D) (-1) (-((ν : ℤ) + 1))) :=
  ⟨laIsPeriod_of δ M hA hd ν s, period_lattice_bounds_of_known δ M ν s (laIsPeriod_of δ M hA hd ν s)⟩
end Formalism.MainNotions.BridgeLemma
