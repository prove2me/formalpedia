-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.isInternal_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:28:41.220222+00:00
-- url     : https://prove2.me/submissions/9de339bb-9201-4c6e-a575-f3598443dc93

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_88.hex_db.Thm_GlobalTheory_Serre_Lie_iSupIndep_eig
import Theorems.hex_45.hex_4e.Thm_GlobalTheory_Serre_Lie_lieMult_id_iff
import Theorems.hex_94.hex_98.Thm_GlobalTheory_Serre_IsTensor_lieMult_line
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_Serre_finrank_fractionalIdeal_restrict
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_Serre_ringOfIntegers_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open GlobalTheory.GrpTangent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {k : Type} [Field k] {O O' : Type} [CommRing O] [CommRing O']
open GlobalTheory.Serre.IsTensor
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H]
open NumberField
variable [CharZero k] {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  {a : OAct (𝓞 K) G} {b : OAct (𝓞 K) H}
variable {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E}
variable {G₁ H₁ : Over (Sp k)} [GrpObj G₁] [GrpObj H₁] [IsCommMonObj G₁] [IsCommMonObj H₁]
  {a₁ : OAct (𝓞 K) G₁} {b₁ : OAct (𝓞 K) H₁}
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution [Algebra K k] [DecidableEq (E →ₐ[K] k)] (h : IsTensor H₁ b₁ G₁ a₁ I)
    (hI : I ≠ 0) (hk : ∀ x : E, ((minpoly K x).map (algebraMap K k)).Splits)
    {v : epsR k ⟶ G₁} (hv : IsLieBasis ![v])
    (hτ : ∀ x : 𝓞 K, (v ≫ a₁.act x).left = spMap (epsScaleR (algebraMap K k x)) ≫ v.left) :
    DirectSum.IsInternal fun σ : E →ₐ[K] k ↦
      Lie.eig (h.algAct (𝓞 E)) ((σ : E →+* k).comp (algebraMap (𝓞 E) E)) := by
  let r (σ : E →ₐ[K] k) : 𝓞 E →+* k := (σ : E →+* k).comp (algebraMap (𝓞 E) E)
  have hr : Function.Injective r := fun σ σ' e ↦ AlgHom.coe_ringHom_injective
    (IsFractionRing.ringHom_ext (A := 𝓞 E) fun x ↦ congr($e x))
  have hind : iSupIndep fun σ ↦ Lie.eig (h.algAct (𝓞 E)) (r σ) := (Lie.iSupIndep_eig _).comp hr
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind ?_
  have hw : ∀ σ, ∃ w ∈ Lie.eig (h.algAct (𝓞 E)) (r σ), w ≠ 0 := fun σ ↦ by
    obtain ⟨u⟩ := (Lie.lieMult_id_iff _ _ _).mp ((h.lieMult_line hI
      (τ₀ := (algebraMap K k).comp (algebraMap (𝓞 K) K)) hv hτ (r σ)).1
        (RingHom.ext fun x ↦ σ.commutes x))
    exact ⟨u 0, (u 0).2, fun e ↦ u.ne_zero 0 (Subtype.ext e)⟩
  choose w hw hw₀ using hw
  let : Algebra (𝓞 K) k := ((algebraMap K k).comp (algebraMap (𝓞 K) K)).toAlgebra
  have : FaithfulSMul (𝓞 K) k :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (ringOfIntegers_injective k K _)
  let e := h.lieEquivLine (h.algAct (𝓞 E)) hv hτ
  have : Module.Finite k (Lie (h.algAct (𝓞 E))) := .equiv e
  have hspan := (hind.linearIndependent _ hw hw₀).span_eq_top_of_card_eq_finrank' (by
    rw [AlgHom.card_of_splits K E k hk, ← e.finrank_eq,
      (TensorProduct.isBaseChange (𝓞 K) I k).finrank_eq, finrank_fractionalIdeal_restrict K E hI])
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨σ, rfl⟩
  exact Submodule.mem_iSup_of_mem σ (hw σ)
end GlobalTheory.Serre.IsTensor
