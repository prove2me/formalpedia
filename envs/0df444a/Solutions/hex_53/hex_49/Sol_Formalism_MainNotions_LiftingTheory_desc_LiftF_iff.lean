-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.desc_LiftF_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:50.612817+00:00
-- url     : https://prove2.me/submissions/10c271a8-5318-487b-8228-52f881d89f91

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_55.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_desc_mem_H1fT_iff
import Theorems.hex_11.hex_a4.Thm_Formalism_MainNotions_LiftingTheory_desc_mem_ImF_of_cls
import Theorems.hex_99.hex_60.Thm_Formalism_MainNotions_LiftingTheory_desc_cls_mem_of_ImF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace G] [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    [Module O V'] [IsScalarTower O LL V'] {ρ' : Representation LL G V'}
    [TopologicalSpace V'] [ContinuousAdd V'] [ContinuousConstSMul LL V']
    {L : Lattice (O := O) ρ} {L' : Lattice (O := O) ρ'} (F : LatHom L L')
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (e : ℕ) :
    F.LiftF PD e ↔ ∀ κ ∈ latticeFiniteCohomology PD L', ∃ κ₁ ∈ latticeFiniteCohomology PD L, F.H1map κ₁ = ((PD.p : O) ^ e) • κ := by
  constructor
  · intro h κ hκ
    obtain ⟨c, hc, rfl⟩ := (desc_mem_H1fT_iff PD κ).1 hκ
    have h1 := desc_cls_mem_of_ImF PD F (((PD.p : O) ^ e) • c) (h c hc)
    obtain ⟨κ₁, hκ₁, h2⟩ := h1
    exact ⟨κ₁, hκ₁, by rw [h2, map_smul]⟩
  · intro h c hc
    have hcZ : c ∈ latticeCocycles L' := hc.1
    obtain ⟨κ₁, hκ₁, h2⟩ := h (descCls L' ⟨c, hcZ⟩) ((desc_mem_H1fT_iff PD _).2 ⟨⟨c, hcZ⟩, hc, rfl⟩)
    have h3 : descCls L' (((PD.p : O) ^ e) • (⟨c, hcZ⟩ : ↥(latticeCocycles L'))) ∈ (latticeFiniteCohomology PD L).map F.H1map :=
      ⟨κ₁, hκ₁, by rw [h2, map_smul]⟩
    exact desc_mem_ImF_of_cls PD F _ h3
end Formalism.MainNotions.LiftingTheory
