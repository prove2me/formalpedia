-- Prove2me | solution 1 for GlobalTheory.ThetaTrace.card_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:40.367061+00:00
-- url     : https://prove2.me/submissions/d46b103a-b424-43a9-940e-67ab6e0beaf5

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_b9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_84.hex_74.Thm_GlobalTheory_HeckeKerModel_heckeKer_zero
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {ψ : pullback Xo.univ.t.G.hom x ⟶ pullback Xo.univ.t.G.hom x'}
  {ψp : (Over.mk x ⟶ Xo.univ.t.G) →* (Over.mk x' ⟶ Xo.univ.t.G)}
namespace GlobalTheory.ThetaTrace
theorem _root_.solution {P : Ideal (𝓞 E)} {i n : ℕ} (hp : 0 < p) (hC : Xo.univ.t.HeckeKer (Over.mk x) Dw P p i C)
    {r : Fin n → (Over.mk x ⟶ Xo.univ.t.G)} (hr : IsRepsModTors C p r) : n = Ideal.absNorm P ^ i := by
  obtain ⟨β, hβ⟩ := Spec.map_surjective (x ≫ Xo.s)
  have h₀ := (HeckeKerModel.heckeKer_zero Xo.univ Ω x β.hom hβ.symm P p hp).2.2.2.2.1
  have h₁ := hC.2.2.2.2.1
  have h₂ := hC.2.2.2.2.2
  have h₃ := hr.card
  have e : Nat.card {c // c ∈ C ∧ c ^ p = 1} = Nat.card ((C : Set (Over.mk x ⟶ Xo.univ.t.G)) ∩
      Xo.univ.t.tors (Over.mk x) (Ideal.span {(p : 𝓞 E)}) : Set (Over.mk x ⟶ Xo.univ.t.G)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a =>
      and_congr_right fun _ => (HeckeKerModel.mem_tors_span _ a p).symm)
  have h₄ := h₃.symm.trans (h₁.trans (h₀.symm.trans (h₂.trans (by rw [← e]))))
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => ?_) h₄
  rw [h0, zero_mul, h₁] at h₃
  exact pow_ne_zero _ hp.ne' h₃
end GlobalTheory.ThetaTrace
