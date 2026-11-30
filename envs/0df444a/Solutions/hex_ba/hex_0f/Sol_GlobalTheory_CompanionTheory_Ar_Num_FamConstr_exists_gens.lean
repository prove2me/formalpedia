-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.exists_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:45.13054+00:00
-- url     : https://prove2.me/submissions/9ef40283-f751-478d-85e0-fcd8c5f5569b

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_smul_mem_span
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution (R : Subalgebra o Ω) (r : ℕ) (L : AddSubgroup E) (h : LocFree R r L) :
    ∃ S : Finset E, (S : Set E) ⊆ L ∧ L ≤ spanOver R (S : Set E) := by
  let N : Submodule R E :=
    { toAddSubmonoid := L.toAddSubmonoid
      smul_mem' := fun a e he => h.1 a a.2 e he }
  have hN : N.toAddSubgroup = L := by
    ext e
    rfl
  have hfin : Module.Finite R N := (GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.main R r N (by rw [hN]; exact h)).1
  obtain ⟨S, hS⟩ := (Module.Finite.iff_fg).1 hfin
  refine ⟨S, fun e he => ?_, fun e he => ?_⟩
  · have : e ∈ N := hS ▸ Submodule.subset_span he
    exact this
  · have hall : ∀ y ∈ Submodule.span R (S : Set E), y ∈ spanOver R (S : Set E) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact AddSubgroup.subset_closure ⟨1, one_mem _, y, hy, by simp⟩
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul a b _ hb => exact smul_mem_span R _ a.2 hb
    exact hall e (by rw [hS]; exact he)
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
