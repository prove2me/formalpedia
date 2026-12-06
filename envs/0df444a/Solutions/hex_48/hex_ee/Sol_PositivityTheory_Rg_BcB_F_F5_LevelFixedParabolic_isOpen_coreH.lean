-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic.isOpen_coreH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:48.410806+00:00
-- url     : https://prove2.me/submissions/bfffb100-3444-4a10-a8bf-9c505752a1b5

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_00.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PLevelFactorB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SmGL.DepthZero GlobalTheory.LocLanglands.SphFac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
namespace PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
theorem _root_.solution {K : Subgroup (GL n k)} (hK : IsOpen (K : Set (GL n k))) :
    IsOpen (coreH k n K : Set (GL n k)) := by
  haveI : CompactSpace (KO k n) := isCompact_iff_compactSpace.1 GlobalTheory.SplitFlip.isCompact_KO
  have hU : IsOpen ((K.subgroupOf (KO k n) : Subgroup (KO k n)) : Set (KO k n)) :=
    hK.preimage continuous_subtype_val
  haveI : Finite (KO k n ⧸ K.subgroupOf (KO k n)) := Subgroup.quotient_finite_of_isOpen _ hU
  haveI : (K.subgroupOf (KO k n)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hC : IsClosed (((K.subgroupOf (KO k n)).normalCore : Subgroup (KO k n)) : Set (KO k n)) :=
    Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hU)
  have hO := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hC
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 hO
  convert ht.inter GlobalTheory.SplitFlip.isOpen_KO using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt : y ∈ Subtype.val ⁻¹' t := by rw [hts]; exact hy
    exact ⟨hyt, y.2⟩
  · rintro ⟨hxt, hxK⟩
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    have : (⟨x, hxK⟩ : KO k n) ∈ Subtype.val ⁻¹' t := hxt
    rw [hts] at this
    exact this
end PositivityTheory.Rg.BcB.F.F5.LevelFixedParabolic
