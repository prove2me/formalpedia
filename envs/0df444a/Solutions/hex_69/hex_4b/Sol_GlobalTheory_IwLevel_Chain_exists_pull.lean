-- Prove2me | solution 1 for GlobalTheory.IwLevel.Chain.exists_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:57.55148+00:00
-- url     : https://prove2.me/submissions/b5120f8e-e444-44dc-9385-4203ee5ca465

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel
variable {S S' : Scheme.{0}} {O : Type} [Ring O]
variable {A : Over S} [GrpObj A] [IsCommMonObj A]
attribute [instance] Chain.grp Chain.comm
namespace GlobalTheory.IwLevel
namespace Chain
theorem _root_.solution {A' : Over S'} [GrpObj A'] [IsCommMonObj A'] {ρ' : RingAct A' O} {ρ : RingAct A O}
    {𝔴 : Ideal O} {d n : ℕ} (C : Chain ρ 𝔴 d n) {f : S' ⟶ S} {u : A'.left ⟶ A.left} (hu : IsGrpPullback A' A f u)
    (hact : ∀ a, (ρ'.act a).left ≫ u = u ≫ (ρ.act a).left) :
    ∃ C' : Chain ρ' 𝔴 d n, Nonempty (ChainMap C' C f u) := by
  have hp := isGrpPullback_pullback A f
  obtain ⟨e, he, he'⟩ := grpPullback_iso hu hp
  have hl : IsLin ρ' (actPull ρ f) e.hom := ⟨he, fun a => Over.OverMorphism.ext (hp.1.hom_ext (by
    have h : ((actPull ρ f).act a).left ≫ pullback.fst A.hom f = pullback.fst A.hom f ≫ (ρ.act a).left :=
      pullback.lift_fst _ _ _
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, he', h, ← Category.assoc, he', hact])
    (by rw [Over.w, Over.w]))⟩
  let m := ChainMap.pull C f
  exact ⟨(C.pull f).transport e hl, ⟨⟨m.ψ, m.cart, m.act, fun i => by
    change (e.hom.left ≫ ((C.pull f).π i).left) ≫ m.ψ i = _
    rw [Category.assoc, m.π_comm, ← Category.assoc, he']⟩⟩⟩
end Chain
end GlobalTheory.IwLevel
