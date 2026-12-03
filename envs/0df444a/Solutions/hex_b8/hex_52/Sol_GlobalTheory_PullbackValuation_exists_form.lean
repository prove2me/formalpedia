-- Prove2me | solution 1 for GlobalTheory.PullbackValuation.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:50:32.123529+00:00
-- url     : https://prove2.me/submissions/c05179c4-07ba-4b1e-bea1-3002505c9905

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
namespace GlobalTheory.PullbackValuation
theorem _root_.solution {V F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F]
    {ϖ : V} (hϖ : Irreducible ϖ) (v : AddValuation F (WithTop ℚ))
    (hinj : Function.Injective (algebraMap V F)) (h0 : ∀ t, 0 ≤ v (algebraMap V F t)) (h1 : 0 < v (algebraMap V F ϖ))
    {n : ℕ} (b : Fin n → F) (hb : ∀ i, 0 ≤ v (b i)) (i₀ : Fin n) (hi₀ : b i₀ = 1) :
    ∃ l : Submodule.span V (Set.range b) →ₗ[V] V, IsUnit (l ⟨b i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩) ∧
      ∀ x : Submodule.span V (Set.range b), 0 < v x.1 → ϖ ∣ l x := by
  have : FaithfulSMul V F := (faithfulSMul_iff_algebraMap_injective V F).2 hinj
  let N : Submodule V F := Submodule.span V (Set.range b)
  have : Module.Finite V N := Module.Finite.span_of_finite V (Set.finite_range b)
  have nn : ∀ x ∈ N, 0 ≤ v x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hb i
    | zero => rw [AddValuation.map_zero]; exact le_top
    | add x y _ _ hx hy => exact v.map_le_add hx hy
    | smul r x _ hx => rw [Algebra.smul_def, AddValuation.map_mul]; exact add_nonneg (h0 r) hx
  let P : Submodule V N :=
    { carrier := {x | 0 < v x.1}
      add_mem' := fun hx hy => v.map_lt_add hx hy
      zero_mem' := by show 0 < v 0; rw [AddValuation.map_zero]; exact WithTop.top_pos
      smul_mem' := fun r x hx => by
        show 0 < v (r • x.1)
        rw [Algebra.smul_def, AddValuation.map_mul]; exact lt_of_lt_of_le hx (le_add_of_nonneg_left (h0 r)) }
  have hm : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have tor : Module.IsTorsionBySet V (N ⧸ P) (IsLocalRing.maximalIdeal V) := by
    rintro x ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    rw [hm] at hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    refine (Submodule.Quotient.mk_eq_zero P).2 ?_
    show 0 < v ((s * ϖ) • x.1)
    rw [Algebra.smul_def, (algebraMap V F).map_mul, AddValuation.map_mul, AddValuation.map_mul]
    exact lt_of_lt_of_le h1 ((le_add_of_nonneg_left (h0 s)).trans (le_add_of_nonneg_right (nn _ x.2)))
  let _ := tor.module
  have := tor.isScalarTower (S := V)
  let _ := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
  let one : N := ⟨b i₀, Submodule.subset_span ⟨i₀, rfl⟩⟩
  have hne : P.mkQ one ≠ 0 := fun e => by
    have : 0 < v (b i₀) := (Submodule.Quotient.mk_eq_zero P).1 e
    rw [hi₀, AddValuation.map_one] at this
    exact lt_irrefl _ this
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (V ⧸ IsLocalRing.maximalIdeal V) hne
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (IsLocalRing.maximalIdeal V).mkQ
    ((f.restrictScalars V).comp P.mkQ) (IsLocalRing.maximalIdeal V).mkQ_surjective
  refine ⟨l, ?_, fun x hx => ?_⟩
  · by_contra hn
    exact hf ((LinearMap.congr_fun hl one).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hn))
  · have e : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).2 hx
    have : l x ∈ IsLocalRing.maximalIdeal V := (Submodule.Quotient.mk_eq_zero _).1
      ((LinearMap.congr_fun hl x).trans (by show f (P.mkQ x) = 0; rw [e, map_zero]))
    rw [hm] at this
    exact Ideal.mem_span_singleton.1 this
end GlobalTheory.PullbackValuation
