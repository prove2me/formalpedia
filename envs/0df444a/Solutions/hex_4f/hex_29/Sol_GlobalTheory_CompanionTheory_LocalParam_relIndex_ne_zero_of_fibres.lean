-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalParam.relIndex_ne_zero_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:12:04.6001+00:00
-- url     : https://prove2.me/submissions/2c2e4926-b768-44a2-aff0-5b72534f06d4

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
theorem solution {G S : Type*} [Group G] {H U : Subgroup G} (f : G → S)
    (hf : (f '' (U : Set G)).Finite)
    (hfib : ∀ u ∈ U, ∀ v ∈ U, f u = f v → u⁻¹ * v ∈ H) : H.relIndex U ≠ 0 := by
  have hfin : Finite (f '' (U : Set G)) := hf
  have : Finite (↥U ⧸ H.subgroupOf U) := by
    refine Finite.of_injective (fun a : ↥U ⧸ H.subgroupOf U =>
      (⟨f (a.out : G), _, a.out.2, rfl⟩ : f '' (U : Set G))) ?_
    intro a b hab
    have h1 : f (a.out : G) = f (b.out : G) := congrArg Subtype.val hab
    have h2 := hfib _ a.out.2 _ b.out.2 h1
    calc a = QuotientGroup.mk a.out := (QuotientGroup.out_eq' a).symm
      _ = QuotientGroup.mk b.out := QuotientGroup.eq.2 (by
        rw [Subgroup.mem_subgroupOf]; simpa using h2)
      _ = b := QuotientGroup.out_eq' b
  exact Subgroup.index_ne_zero_of_finite
