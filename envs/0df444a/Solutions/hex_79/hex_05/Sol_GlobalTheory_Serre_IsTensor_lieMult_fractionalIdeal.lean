-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.lieMult_fractionalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:05.824838+00:00
-- url     : https://prove2.me/submissions/f7cdbca1-d7c9-4991-8cf9-92ba79abf03b

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_e1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedRingOfIntegers
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Theorems.hex_1b.hex_13.Thm_GlobalTheory_Serre_IsTensor_lieMult
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_Serre_finrank_fractionalIdeal
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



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
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution (h : IsTensor H b G a I) (hI : I ≠ 0) (t : Sp k ⟶ S)
    (τ : 𝓞 E →+* k) {n : ℕ} (hn : LieMult a t (τ.comp (algebraMap (𝓞 K) (𝓞 E))) n) :
    LieMult (h.algAct (𝓞 E)) t τ n := by
  simpa only [finrank_fractionalIdeal E hI, _root_.mul_one] using h.lieMult t τ hn
end GlobalTheory.Serre.IsTensor
