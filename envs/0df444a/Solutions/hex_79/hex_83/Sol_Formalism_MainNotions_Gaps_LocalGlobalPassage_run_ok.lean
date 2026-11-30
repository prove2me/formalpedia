-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.run_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:41:36.535405+00:00
-- url     : https://prove2.me/submissions/4000e6fa-758e-487f-a890-af281fc7b004

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_9c.hex_b0.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1
import Theorems.hex_22.hex_81.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1c
import Theorems.hex_66.hex_80.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l1b
import Theorems.hex_c7.hex_8c.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l2
import Theorems.hex_51.hex_ec.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_mono
import Theorems.hex_66.hex_0e.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_top
import Theorems.hex_9d.hex_fc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l5
import Theorems.hex_39.hex_9f.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_RemOK_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (O : OnObj S P' c) {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} [Algebra B.KO K]
    (t : TheoremZeroData O B P) (k : Bool) (j : Bs.J) (h : (t.run k j).Concl) :
    ∃ r : HeightOneSpectrum (𝓞 B.KO) → ℝ, (∀ la, 0 ≤ r la) ∧ Summable (fun la => r la * Formalism.BasicNotions.lw B.KO la) ∧
      (∑' la, r la * Formalism.BasicNotions.lw B.KO la) ≤ (t.run k j).β ∧
      (∀ v, Submodule.span K (t.ThR k v j : Set (Fin (O.nZ j) → K)) = ⊤) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), RemOK v (O.Ms j) (t.ThR k v j) (t.ER k v j)
        ((v.asIdeal.ramificationIdx (𝓞 B.KO) : ℝ) * r (v.under (𝓞 B.KO))) := by
  obtain ⟨r, h0, h1, h2, h3⟩ := l2 (t.run k j) (fun la => l1 la) (fun la => l1b la) (fun la => l1c la) (t.isLattice_lattice k j) h
  have hMs : O.Ms j = up (t.ι k j) (t.run k j).M0 := t.Ms_eq k j
  have htop : Submodule.span K (Set.range (t.ι k j)) = ⊤ := by
    rw [eq_top_iff, ← t.Ms_top j, hMs]
    have hsub : up (t.ι k j) (t.run k j).M0 ≤ (Submodule.span K (Set.range (t.ι k j))).restrictScalars (𝓞 K) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, _, rfl⟩
      exact Submodule.subset_span ⟨z, rfl⟩
    exact Submodule.span_le.mpr hsub
  have hle : ∀ v, up (t.ι k j) ((t.run k j).M0 ⊓ (t.run k j).Th0) ≤ t.ThR k v j := fun v =>
    (up_mono _ inf_le_right).trans (t.Th_le k v j)
  refine ⟨r, h0, h1, h2, fun v => ?_, fun v => ?_⟩
  · rw [eq_top_iff, ← up_top (t.ι k j) htop (h3 (v.under (𝓞 B.KO))).1]
    exact Submodule.span_mono (hle v)
  · rw [hMs]
    have hge : ((t.run k j).T : ℝ) * (t.run k j).nus (v.under (𝓞 B.KO)) ≤
        ((max (t.e0 k (v.under (𝓞 B.KO)) j) 0 : ℤ) : ℝ) :=
      (t.exponent_bound_ter k _ j).trans (by exact_mod_cast le_max_left _ _)
    have hE' : ((((v.asIdeal.ramificationIdx (𝓞 B.KO) : ℤ) * max (t.e0 k (v.under (𝓞 B.KO)) j) 0).toNat : ℕ) : ℤ) =
        (v.asIdeal.ramificationIdx (𝓞 B.KO) : ℤ) * max (t.e0 k (v.under (𝓞 B.KO)) j) 0 :=
      Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _))
    have hle' : ((v.asIdeal.ramificationIdx (𝓞 B.KO) : ℤ) * max (t.e0 k (v.under (𝓞 B.KO)) j) 0).toNat ≤ t.ER k v j := by
      have h5 : (v.asIdeal.ramificationIdx (𝓞 B.KO) : ℤ) * max (t.e0 k (v.under (𝓞 B.KO)) j) 0 ≤ (t.ER k v j : ℤ) := by
        rcases max_choice (t.e0 k (v.under (𝓞 B.KO)) j) 0 with hm | hm
        · rw [hm]; exact t.E_le k v j
        · rw [hm, mul_zero]; exact Int.natCast_nonneg _
      omega
    exact RemOK.mono hle' (l5 (t.ι k j) (t.indep k j) htop _ _ (t.isLattice_lattice k j).fg (t.isLattice_lattice k j).span_eq_top
      (h3 (v.under (𝓞 B.KO))).1 inf_le_left v _ _ _ hE'
      ((h3 (v.under (𝓞 B.KO))).2 _ hge) _ (hle v))
end Formalism.MainNotions.Gaps.LocalGlobalPassage
