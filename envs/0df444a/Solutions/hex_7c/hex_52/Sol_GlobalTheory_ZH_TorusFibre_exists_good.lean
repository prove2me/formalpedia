-- Prove2me | solution 1 for GlobalTheory.ZH.TorusFibre.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:18.913801+00:00
-- url     : https://prove2.me/submissions/78eea9fc-a522-48b2-8e72-cbf363bd173c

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
import Theorems.hex_8c.hex_a7.Thm_GlobalTheory_ZH_TorusFibre_bijective_constFn
import Theorems.hex_fb.hex_b7.Thm_GlobalTheory_ZH_TorusFibre_constFn_zero
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_ZH_TorusFibre_exists_sec
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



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
theorem _root_.solution (E : SplitExt (Sp k)) (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (D : E.GtDatum G)
    [IsIso E.B.hom] (ha : IsAffine E.B.left) (j : E.ChartIdx) (hj : ⊤ ≤ E.chart j) (N : ℕ)
    (q : QuadraticMap ℤ E.X ℝ) (hq : Filter.Tendsto q Filter.cofinite Filter.atTop)
    (J : Type) [Fintype J] (c : E.X → J) (hc : Function.Surjective c)
    (hcl : ∀ α β, c α = c β ↔ ∃ m, α = β + N • m) :
    ∃ (cls : J → E.X) (F : J → ((trivPre E G D ha j hj).H 1).Sec),
      (∀ i, c (cls i) = i) ∧ (trivPre E G D ha j hj).Good N q cls F := by
  classical
  have hmin : ∀ i, ∃ α ∈ {β | c β = i}, ∀ β ∈ {β | c β = i}, q α ≤ q β := fun i =>
    Filter.Tendsto.exists_within_forall_le (hc i) hq
  choose cls hcls hle using hmin
  have hfin : ∀ i, {β | Short q N β ∧ c β = i}.Finite := by
    intro i
    have h := (hq.eventually (Filter.eventually_gt_atTop (q (cls i))))
    refine (Filter.eventually_cofinite.1 h).subset ?_
    rintro β ⟨hs, hb⟩
    obtain ⟨m, hm⟩ := (hcl (cls i) β).1 ((hcls i).trans hb.symm)
    simpa [hm] using hs m
  choose F hF using fun i => exists_sec E G D ha j hj (hfin i).toFinset
  have hiff : ∀ α i, (∃ m, α = cls i + N • m) ↔ c α = i := fun α i => by
    rw [← hcl, hcls i]
  have hsum : ∀ α, Short q N α → ∀ a : J → k, ∀ l,
      ∑ i, constFn (trivPre E G D ha j hj).E.B.hom _ (a i) * (trivPre E G D ha j hj).wt (F i) α l =
        constFn E.B.hom ⊤ (a (c α)) := by
    intro α hα a l
    rw [Finset.sum_eq_single (c α)]
    · rw [(hF (c α) α l).1 (by simpa using hα)]; exact _root_.mul_one _
    · intro i _ hi
      rw [(hF i α l).2 (by simp [hi.symm])]; exact mul_zero _
    · simp
  refine ⟨cls, F, hcls, hq, fun i m => hle i _ ((hiff _ i).1 ⟨m, rfl⟩), ?_, ?_, ?_⟩
  · rintro i β ⟨l, hl⟩
    have : β ∈ (hfin i).toFinset := by
      by_contra h
      exact hl ((hF i β l).2 h)
    have := (Set.Finite.mem_toFinset _).1 this
    exact ⟨this.1, (hiff β i).2 this.2⟩
  · intro α hα φ _
    obtain ⟨b, hb⟩ := (bijective_constFn E.B.hom).2 ((trivPre E G D ha j hj).wt φ α PUnit.unit)
    refine ⟨Pi.single (c α) b, fun i hi => (hiff α i).2 ?_, fun l => ?_⟩
    · by_contra h
      exact hi (Pi.single_eq_of_ne (Ne.symm h) _)
    · refine Eq.trans ?_ (hsum α hα _ l).symm
      rw [Pi.single_eq_same, hb]; rfl
  · intro α hα a ha' h
    have h0 : a (c α) = 0 := (bijective_constFn E.B.hom).1
      (((hsum α hα a PUnit.unit).symm.trans (h PUnit.unit)).trans (constFn_zero _ _).symm)
    funext i
    by_contra hi
    exact hi ((hiff α i).1 (ha' i hi) ▸ h0)
end GlobalTheory.ZH.TorusFibre
