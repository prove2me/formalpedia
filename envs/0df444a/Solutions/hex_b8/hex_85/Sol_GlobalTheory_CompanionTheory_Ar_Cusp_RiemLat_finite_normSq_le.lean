-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat.finite_normSq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T17:34:54.55249+00:00
-- url     : https://prove2.me/submissions/bd411f32-3223-4d26-9dbc-65c09f1b77d0

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_b7.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMahlerCompactness
import Definitions.hex_14.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFundamentalSet
import Theorems.hex_41.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_normSq_nonneg
import Theorems.hex_73.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_form_sq_le
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
namespace RiemLat
theorem _root_.solution (R : RiemLat E g Λ) (c : ℝ) : {x | R.normSq x ≤ c}.Finite := by
  haveI := R.free
  haveI := R.fin
  let b := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : ι, c * R.normSq (b i) ≤ (N : ℝ) ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i : ι, |c * R.normSq (b i)| + 1)
    refine ⟨N, fun i => ?_⟩
    have h1 : |c * R.normSq (b i)| ≤ ∑ i : ι, |c * R.normSq (b i)| :=
      Finset.single_le_sum (f := fun i : ι => |c * R.normSq (b i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (c * R.normSq (b i))
    have h3 : (0 : ℝ) ≤ ∑ i : ι, |c * R.normSq (b i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have hfin : (Set.pi Set.univ fun _ : ι => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun x (i : ι) => R.form x (b i)) (hfin.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ i -
    have h1 := R.form_sq_le x (b i)
    have h2 : R.normSq x * R.normSq (b i) ≤ c * R.normSq (b i) :=
      mul_le_mul_of_nonneg_right hx (R.normSq_nonneg _)
    have h3 : ((R.form x (b i) : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := h1.trans (h2.trans (hN i))
    have h4 := abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))
    constructor
    · have := h4.1
      exact_mod_cast this
    · have := h4.2
      exact_mod_cast this
  · intro x _ y _ hxy
    refine R.unimod.1 (b.ext fun i => ?_)
    exact congrFun hxy i
end RiemLat
end GlobalTheory.CompanionTheory.Ar.Cusp
