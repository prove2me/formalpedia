-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.eq_zero_of_isDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:54:31.002358+00:00
-- url     : https://prove2.me/submissions/e35dfd52-6d2f-40db-a308-d1ccfb218e42

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_ArchMetricCompare_isTangent_zero
import Theorems.hex_7a.hex_f1.Thm_GlobalTheory_ArchMetricCompare_isDiff_zero
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_ArchMetricCompare_ex_translate
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_80.hex_39.Thm_GlobalTheory_TangentOrigin_tangent_mem_iff
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {w : Fin g → ℂ} (h : u.IsDiff w (toUnit (epsR ℂ) ≫ η[A])) : w = 0 := by
  have h₀ : ∀ (U : A.left.Opens), ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U → ∀ f : Γ(A.left, U),
      fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 w = 0 := fun U hU f => by
    have h₁ := (TangentOrigin.tangent_mem_iff (u := u) (isTangent_zero A) U).2 hU
    rw [← h U h₁ f, isDiff_zero u U h₁ f, map_zero]
  have h₁ : ∀ (U : A.left.Opens) (f : Γ(A.left, U)) (z : Fin g → ℂ), ⊤ ≤ (u.ex z).left ⁻¹ᵁ U →
      fderiv ℂ (fun y => valAt' (u.ex y).left U f) z w = 0 := fun U f z hz => by
    have e := h₀ (((toUnit A ≫ u.ex z) * 𝟙 A).left ⁻¹ᵁ U)
      (by rw [← top_le_preimage_comp, ex_translate, add_zero]; exact hz)
      ((((toUnit A ≫ u.ex z) * 𝟙 A).left.app U).hom f)
    simp only [valAt'_comp, ex_translate] at e
    rw [fderiv_comp_add_left (f := fun y => valAt' (u.ex y).left U f), add_zero] at e
    exact e
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
    (x := (u.ex 0).left (default : PrimeSpectrum ℂ)) (U := ⊤) trivial
  have h0 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U := (top_le_preimage_iff_mem _ _).2 hx
  have hl : Continuous fun s : ℂ => s • w := by fun_prop
  have ht : Tendsto (fun s : ℂ => s • w) (𝓝 0) (𝓝 0) := by simpa using hl.tendsto 0
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ht.eventually (TangentOrigin.eventually_mem u h0))
  have hd : ∀ (f : Γ(A.left, U)), ∀ s ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun s : ℂ => valAt' (u.ex (s • w)).left U f) 0 s := fun f s hs => by
    have d := ((u.hol U f).2.differentiableAt ((u.hol U f).1.mem_nhds (hb s hs))).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const w)
    rw [one_smul, h₁ U f _ (hb s hs)] at d
    exact d
  have hm : ∀ s ∈ Metric.ball (0 : ℂ) r, s • w ∈ u.Λ := fun s hs => by
    rw [← u.ker, ← TangentOrigin.ex_zero u]
    refine Over.OverMorphism.ext (TangentOrigin.ext_evalPt hU (hb s hs) h0 (RingHom.ext fun f => ?_))
    rw [← TangentOrigin.valAt'_eq_evalPt, ← TangentOrigin.valAt'_eq_evalPt]
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun s hs => (hd f s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd f s hs).deriv) hs
      (Metric.mem_ball_self hr)
    simpa using this
  have := u.discrete
  obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1 (isOpen_discrete ({0} : Set u.Λ))
  have hV0 : (0 : Fin g → ℂ) ∈ V := by
    have : (0 : u.Λ) ∈ Subtype.val ⁻¹' V := by rw [hV']; rfl
    exact this
  have he : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • w ∈ V ∧ s ∈ Metric.ball (0 : ℂ) r :=
    ((ht.eventually (hV.mem_nhds hV0)).and (Metric.ball_mem_nhds _ hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ := (he.and self_mem_nhdsWithin).exists
  have : (⟨s • w, hm s hs'⟩ : u.Λ) ∈ ({0} : Set u.Λ) := by rw [← hV']; exact hs
  exact (smul_eq_zero.1 (congrArg Subtype.val this)).resolve_left hs0
end GlobalTheory.ArchMetricCompare
