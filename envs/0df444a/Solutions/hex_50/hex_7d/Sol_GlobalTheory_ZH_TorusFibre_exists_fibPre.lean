-- Prove2me | solution 1 for GlobalTheory.ZH.TorusFibre.exists_fibPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:32:23.052562+00:00
-- url     : https://prove2.me/submissions/6cdf8fe5-78ba-4657-bead-ebe299bcfc49

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_7c.hex_52.Thm_GlobalTheory_ZH_TorusFibre_exists_good
import Theorems.hex_db.hex_5e.Thm_GlobalTheory_UU_exists_gtDatum_prod
import Theorems.hex_3a.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_isLB_local
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.TorusFibre
variable {k : Type} [Field k]
namespace GlobalTheory.ZH.TorusFibre
theorem _root_.solution (k : Type) [Field k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] :
    ∃ (Φ : FibPre k) (_ : Φ.E.X ≃ₗ[ℤ] X), (∀ N, ∃ π : Φ.Pol N, π.PB.g = 0) ∧
      ∀ (N : ℕ) (q : QuadraticMap ℤ Φ.E.X ℝ), Filter.Tendsto q Filter.cofinite Filter.atTop →
        ∀ (J : Type) [Fintype J] (c : Φ.E.X → J), Function.Surjective c → (∀ α β, c α = c β ↔ ∃ m, α = β + N • m) →
          ∃ (cls : J → Φ.E.X) (F : J → (Φ.H 1).Sec), (∀ i, c (cls i) = i) ∧ Φ.Good N q cls F := by
  let P := Out.Inh.zeroPolAV (Sp k)
  obtain ⟨O, h₁, h₂, h₃, D, -⟩ := GlobalTheory.UU.exists_gtDatum_prod (X := X) P.A P.isAb
  let E : SplitExt (Sp k) := SplitExt.mk P.A P.isAb X O h₁ h₂ h₃
  have := P.isAb.comm
  have : IsIso E.B.hom := by show IsIso (𝟙 (Sp k)); infer_instance
  have ha : IsAffine E.B.left := by show IsAffine (Sp k); infer_instance
  have hch : ∀ M : LB (Sp k), M.IsLB → ∃ i, ⊤ ≤ M.U i := by
    intro M hM
    have : (default : PrimeSpectrum k) ∈ ⨆ i, M.U i := by rw [hM.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact ⟨i, fun x _ => by
      have : x = (default : PrimeSpectrum k) := Subsingleton.elim (α := PrimeSpectrum k) _ _
      rw [this]; exact hi⟩
  have hiso : ∀ L M : LB (Sp k), L.IsLB → M.IsLB → LBIso L M := fun L M hL hM =>
    DVR.exists_gen_of_isLB_local (V := k) _ (LB.isLB_div hM hL)
  choose j hj using fun b => hch (E.O (E.basis b)).L (E.O (E.basis b)).isLB
  have hj' : ⊤ ≤ E.chart j := by
    intro x _
    have : (⨅ b, (E.O (E.basis b)).L.U (j b)) = ⊤ := iInf_eq_top.2 fun b => top_unique (hj b)
    show x ∈ ⨅ b, (E.O (E.basis b)).L.U (j b)
    rw [this]; trivial
  refine ⟨trivPre E _ D ha j hj', LinearEquiv.refl ℤ X, fun N => ⟨⟨P, Iso.refl _, ?_, fun _ => 1, ?_, fun α => ?_⟩, rfl⟩,
    fun N q hq J _ c hc hcl => exists_good E _ D ha j hj' N q hq J c hc hcl⟩
  · show IsMonHom (𝟙 P.A); infer_instance
  · exact hiso _ _ (Out.Inh.trivLB_isLB _) (LB.isLB_pull (LB.isLB_linComb P.isLB _ _) _)
  · exact hiso _ _ (E.O α).isLB (LB.isLB_linComb P.isLB _ _)
end GlobalTheory.ZH.TorusFibre
