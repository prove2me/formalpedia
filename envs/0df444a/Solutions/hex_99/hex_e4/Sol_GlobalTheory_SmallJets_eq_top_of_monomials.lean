-- Prove2me | solution 1 for GlobalTheory.SmallJets.eq_top_of_monomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:01:46.712698+00:00
-- url     : https://prove2.me/submissions/d2db787f-7cb6-44a1-b8ca-58bacb9d59a8

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
namespace GlobalTheory.SmallJets
theorem _root_.solution {S A : Type} [CommRing S] [CommRing A] (f : S →+* A) (I : Ideal A) (n : ℕ)
    (hI : I ^ (n + 1) = ⊥) (hc : ∀ a, ∃ s, a - f s ∈ I) {r : ℕ} (v : Fin r → A) (t : Set A) (ht : I = Ideal.span t)
    (htv : ∀ y ∈ t, (∃ s, y = f s) ∨ ∃ j s s', y = f s * v j + f s') (N : AddSubgroup A)
    (hN : ∀ e : Fin r → ℕ, ∑ j, e j ≤ n → ∀ s, f s * ∏ j, v j ^ e j ∈ N) : N = ⊤ := by
  classical
  letI := f.toAlgebra
  let M : ℕ → Submodule S A := fun m => Submodule.span S {y | ∃ e : Fin r → ℕ, ∑ j, e j ≤ m ∧ y = ∏ j, v j ^ e j}
  have mono : ∀ m, M m ≤ M (m + 1) := fun m => Submodule.span_mono fun y ⟨e, he, hy⟩ => ⟨e, by omega, hy⟩
  have mulv : ∀ m j, ∀ y ∈ M m, y * v j ∈ M (m + 1) := by
    intro m j y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      refine Submodule.subset_span ⟨e + Pi.single j 1, ?_, ?_⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
        omega
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
        simp
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul s a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  have mult : ∀ m, ∀ y ∈ M m, ∀ u ∈ t, y * u ∈ M (m + 1) := by
    intro m y hy u hu
    rcases htv u hu with ⟨s, rfl⟩ | ⟨j, s, s', rfl⟩
    · rw [mul_comm]; exact mono m ((M m).smul_mem s hy)
    · have e : y * (f s * v j + f s') = s • (y * v j) + s' • y := by
        show _ = f s * _ + f s' * _
        ring
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (mulv m j y hy)) (mono m (Submodule.smul_mem _ _ hy))
  have zero : ∀ a, a ∈ M 0 ⊔ (I ^ (0 + 1)).restrictScalars S := fun a => by
    obtain ⟨s, hs⟩ := hc a
    refine Submodule.mem_sup.2 ⟨s • 1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp⟩),
      a - f s, by simpa using hs, ?_⟩
    show f s * 1 + _ = _
    ring
  have step : ∀ m, ∀ a ∈ I ^ m, a ∈ M m ⊔ (I ^ (m + 1)).restrictScalars S := by
    intro m
    induction m with
    | zero => exact fun a _ => zero a
    | succ m ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => add_mem hx hy
      rw [ht] at hy
      induction hy using Submodule.span_induction generalizing x with
      | mem y hy =>
        obtain ⟨p, hp, i, hi, rfl⟩ := Submodule.mem_sup.1 (ih x hx)
        rw [add_mul]
        refine Submodule.add_mem_sup (mult m p hp y hy) ?_
        rw [Submodule.restrictScalars_mem, pow_succ]
        exact Ideal.mul_mem_mul hi (ht ▸ Ideal.subset_span hy)
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem (ha x hx) (hb x hx)
      | smul s a _ ha =>
        rw [smul_eq_mul, ← _root_.mul_assoc]
        exact ha _ (Ideal.mul_mem_right _ _ hx)
  have all : ∀ m a, a ∈ M m ⊔ (I ^ (m + 1)).restrictScalars S := by
    intro m
    induction m with
    | zero => exact zero
    | succ m ih =>
      intro a
      obtain ⟨p, hp, i, hi, rfl⟩ := Submodule.mem_sup.1 (ih a)
      exact add_mem (Submodule.mem_sup_left (mono m hp)) (step (m + 1) i hi)
  have fin : ∀ y ∈ M n, ∀ s, f s * y ∈ N := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨e, he, rfl⟩ := hy; exact hN e he
    | zero => simp
    | add a b _ _ ha hb => intro s; rw [mul_add]; exact add_mem (ha s) (hb s)
    | smul s' a _ ha =>
      intro s
      have := ha (s * s')
      rwa [map_mul, _root_.mul_assoc] at this
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨p, hp, i, hi, rfl⟩ := Submodule.mem_sup.1 (all n a)
  rw [Submodule.restrictScalars_mem, hI, Ideal.mem_bot] at hi
  simpa [hi] using fin p hp 1
end GlobalTheory.SmallJets
