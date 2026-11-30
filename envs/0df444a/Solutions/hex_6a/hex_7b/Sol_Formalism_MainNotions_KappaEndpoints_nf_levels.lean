-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.nf_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:10.310496+00:00
-- url     : https://prove2.me/submissions/d38bedd0-8668-4676-8bb1-9432e746a6f8

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_bc.hex_25.Thm_Formalism_MainNotions_KappaEndpoints_nf_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (F : FlagG S r T) (hT : T ≠ 0) (I : Submodule E S.V) (j : ℕ)
    (h1 : ∀ x ∈ I, x ≠ 0 → ∃ (a : Fin r) (al : E), (nfF F hT).HasLevel x a al ∧ j ≤ a.val)
    (h2 : ∀ a : Fin r, j ≤ a.val → ∃ x ∈ I, ∃ al : E, (nfF F hT).HasLevel x a al) (a : ℕ) :
    (∃ x ∈ I, x ≠ 0 ∧ F.level x = a) ↔ (j + 1 ≤ a ∧ a ≤ r) := by
  constructor
  · rintro ⟨x, hx, hx0, rfl⟩
    obtain ⟨b, al, hl, hjb⟩ := h1 x hx hx0
    rw [nf_level F hT x b al hl]
    exact ⟨by omega, b.2⟩
  · rintro ⟨h1a, h2a⟩
    obtain ⟨x, hx, al, hl⟩ := h2 ⟨a - 1, by omega⟩ (by show j ≤ a - 1; omega)
    have hlev := nf_level F hT x _ al hl
    have hlev' : F.level x = a := by rw [hlev]; show a - 1 + 1 = a; omega
    refine ⟨x, hx, ?_, hlev'⟩
    rintro rfl
    have h0 : F.level 0 = 0 := Nat.sInf_eq_zero.2 (Or.inl (by show (0 : S.V) ∈ F.Xa 0; exact Submodule.zero_mem _))
    omega
end Formalism.MainNotions.KappaEndpoints
