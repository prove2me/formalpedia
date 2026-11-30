-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.NGMassOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:19:38.189421+00:00
-- url     : https://prove2.me/submissions/2c911f01-b5c0-4a07-b456-31e452e1d335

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
import Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_mul
import Theorems.hex_bc.hex_f3.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_inv
import Theorems.hex_8f.hex_69.Thm_Formalism_MainNotions_KappaEndpoints_ng_img_M
import Theorems.hex_c1.hex_df.Thm_Formalism_MainNotions_KappaEndpoints_ng_M_eq
import Theorems.hex_77.hex_6d.Thm_Formalism_MainNotions_KappaEndpoints_ng_Aut_iff
import Theorems.hex_7b.hex_71.Thm_Formalism_MainNotions_KappaEndpoints_mem_normaliser_iff_stabiliser
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable {P : FPair H r}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hP : P.PrimeTo) (hX : H.Xp P.A.f ⊓ H.Xp P.B.f = ⊥) (hC : NGOneClass P) (hB : NGBaseInt P)
    (hU : NGUnimod P) : NGMassOne P := by
  intro d t ht
  have hf := ng_term_f ht
  have it := fun a b => ng_term_int ht (hf b).2 (hf a).1
  have g := ht
  obtain ⟨_, _, ⟨n, hn, e, -⟩, ⟨n', hn', e', -⟩, _⟩ := g
  obtain ⟨s0, hs0, hA0, hB0⟩ := hC 1 P.A.N.one_mem 1 P.B.N.one_mem n hn n' hn' hB
    (fun a b => by have := it a b; rwa [e, e'] at this)
  have hM0 : img s0 (ngM (M := M) P.A.f P.B.f) = ngM (M := M) t.f t.f' := by
    rw [ng_img_M, e, e']
    exact ng_M_eq hA0 hB0
  have hEq : P.St ⊓ Aut t.abelian₂ = P.K0.map (MulAut.conj s0).toMonoidHom := by
    ext s
    constructor
    · rintro ⟨hsS, hsA⟩
      have h1 := (ng_Aut_iff hP hX ht hsS).1 hsA
      refine ⟨s0⁻¹ * s * s0, (mem_normaliser_iff_stabiliser hX).2 ⟨P.St.mul_mem (P.St.mul_mem (P.St.inv_mem hs0) hsS) hs0, ?_⟩, ?_⟩
      · rw [ng_img_mul, ng_img_mul, hM0, h1]
        exact ng_img_inv hM0
      · show s0 * (s0⁻¹ * s * s0) * s0⁻¹ = s
        group
    · rintro ⟨κ, hκ, rfl⟩
      obtain ⟨hκS, hκM⟩ := (mem_normaliser_iff_stabiliser hX).1 hκ
      have hS : s0 * κ * s0⁻¹ ∈ P.St := P.St.mul_mem (P.St.mul_mem hs0 hκS) (P.St.inv_mem hs0)
      refine ⟨hS, (ng_Aut_iff hP hX ht hS).2 ?_⟩
      rw [ng_img_mul, ng_img_mul, ng_img_inv hM0, hκM, hM0]
  unfold mu
  rw [hEq, hU s0 hs0]
  norm_num
end Formalism.MainNotions.KappaEndpoints
