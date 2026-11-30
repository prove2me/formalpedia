-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.Q_inf_X_le_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:23:18.030687+00:00
-- url     : https://prove2.me/submissions/55347aef-6029-459c-ac3b-c12c33007073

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
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_d6.hex_8d.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_z_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') (c : E) (hzc : F'.fl.z - c • F.fl.z ∈ Xsp F ⊔ Xsp F')
    (hk : perpS S (Xplus F ⊔ Xplus F') ⊓ Xsp F = Isp F.fl F'.fl) : t3Q F F' ⊓ Xsp F ≤ Isp F.fl F'.fl := by
  rintro x ⟨hQ, hX⟩
  rw [← hk]
  refine ⟨?_, hX⟩
  have hQ' := (a_mem_orth _ _).1 hQ
  have hzx : S.hT F.fl.z x = 0 := LinearMap.mem_ker.1 (a_z_X F hX)
  have hz'x : S.hT F'.fl.z x = 0 := by
    have e : F'.fl.z = c • F.fl.z + (F'.fl.z - c • F.fl.z) := by abel
    rw [e, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, hzx, smul_zero, zero_add]
    exact hQ' _ hzc
  have hle : F.fl.X ⊔ Submodule.span E {F.fl.z} ⊔ (F'.fl.X ⊔ Submodule.span E {F'.fl.z}) ≤ LinearMap.ker (S.hT.flip x) := by
    refine sup_le (sup_le ?_ (Submodule.span_le.2 ?_)) (sup_le ?_ (Submodule.span_le.2 ?_))
    · intro v hv; exact LinearMap.mem_ker.2 (hQ' v (Submodule.mem_sup_left hv))
    · rintro _ rfl; exact LinearMap.mem_ker.2 hzx
    · intro v hv; exact LinearMap.mem_ker.2 (hQ' v (Submodule.mem_sup_right hv))
    · rintro _ rfl; exact LinearMap.mem_ker.2 hz'x
  exact fun w hw => LinearMap.mem_ker.1 (hle hw)
end Formalism.MainNotions.KappaEndpoints
