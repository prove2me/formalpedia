-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ng_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:11:03.175538+00:00
-- url     : https://prove2.me/submissions/c2df5531-630d-43b4-815f-08ccaf333fad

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
import Theorems.hex_ed.hex_cc.Thm_Formalism_MainNotions_KappaEndpoints_ng_term_split
import Theorems.hex_25.hex_43.Thm_Formalism_MainNotions_KappaEndpoints_ng_K_eq
import Theorems.hex_f5.hex_ed.Thm_Formalism_MainNotions_KappaEndpoints_ng_St_fix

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
theorem _root_.solution (hP : P.PrimeTo) (hX : H.Xp P.A.f ⊓ H.Xp P.B.f = ⊥) (hC : NGOneClass P) {d : Datum P}
    {t₁ t₂ : Term V M r} (h₁ : IsTermOver P d t₁) (h₂ : IsTermOver P d t₂) : TRel P t₁ t₂ := by
  have hs := hP.1
  have hf1 := ng_term_f h₁
  have hf2 := ng_term_f h₂
  have i1 := fun a b => ng_term_int h₁ (hf1 b).2 (hf1 a).1
  have i2 := fun a b => ng_term_int h₂ (hf2 b).2 (hf2 a).1
  have g₁ := h₁
  have g₂ := h₂
  obtain ⟨_, _, ⟨n₁, hn₁, e₁, -⟩, ⟨n₁', hn₁', e₁', -⟩, _⟩ := g₁
  obtain ⟨_, _, ⟨n₂, hn₂, e₂, -⟩, ⟨n₂', hn₂', e₂', -⟩, _⟩ := g₂
  obtain ⟨s, hsS, hA, hB⟩ := hC n₁ hn₁ n₁' hn₁' n₂ hn₂ n₂' hn₂'
    (fun a b => by have := i1 a b; rwa [e₁, e₁'] at this) (fun a b => by have := i2 a b; rwa [e₂, e₂'] at this)
  refine ⟨s, hsS, ?_⟩
  set sO : V →ₗ[M.L.O] V := ((s : V →ₗ[E] V).restrictScalars M.L.O) with hsO
  have hsv : ∀ v, sO v = s v := fun _ => rfl
  have hM : (Submodule.span M.L.O (Set.range (Sum.elim t₁.f t₁.f'))).map sO =
      Submodule.span M.L.O (Set.range (Sum.elim t₂.f t₂.f')) := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Submodule.span_union, Submodule.span_union, Submodule.map_sup,
      Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, e₁, e₁', e₂, e₂']
    exact congrArg₂ _ hA hB
  have hM1 : Submodule.span M.L.O (Set.range (Sum.elim t₁.f t₁.f')) ≤ t₁.abelian₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with b | b
    · exact (hf1 b).1
    · exact (hf1 b).2
  have hM2 : Submodule.span M.L.O (Set.range (Sum.elim t₂.f t₂.f')) ≤ t₂.abelian₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with b | b
    · exact (hf2 b).1
    · exact (hf2 b).2
  unfold img
  rw [← hsO]
  apply le_antisymm
  · intro v hv
    obtain ⟨m0, hm0, hk, hko⟩ := ng_term_split hP h₂ hv
    rw [← hM] at hm0
    obtain ⟨m0', hm0', rfl⟩ := hm0
    refine ⟨m0' + (v - sO m0'), t₁.abelian₂.add_mem (hM1 hm0') (ng_K_eq hP h₂ h₁ hk hko), ?_⟩
    rw [map_add, hsv (v - sO m0'), ng_St_fix hX hsS hko]
    abel
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨m0, hm0, hk, hko⟩ := ng_term_split hP h₁ hv
    have e : sO v = sO m0 + (v - m0) := by
      have : v = m0 + (v - m0) := by abel
      conv_lhs => rw [this]
      rw [map_add, hsv (v - m0), ng_St_fix hX hsS hko]
    rw [e]
    refine t₂.abelian₂.add_mem (hM2 ?_) (ng_K_eq hP h₁ h₂ hk hko)
    rw [← hM]
    exact ⟨m0, hm0, rfl⟩
end Formalism.MainNotions.KappaEndpoints
