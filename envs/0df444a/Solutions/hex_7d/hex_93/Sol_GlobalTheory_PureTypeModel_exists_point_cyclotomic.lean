-- Prove2me | solution 1 for GlobalTheory.PureTypeModel.exists_point_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:07.740838+00:00
-- url     : https://prove2.me/submissions/6cdba74f-0c4f-43d6-8cc8-f80e641cb412

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Theorems.hex_83.hex_9e.Thm_GlobalTheory_PureTypeModel_hypotheses_of_curve
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureTypeModel
theorem _root_.solution (h₁ : N1ab) (h₂ : N1c) (hT : ThetaUnifAV) (hB : Out.PolBaseChangeSt) (hC : CMCurve)
    (h : CMPoint) (A : ℕ) (hA : 0 < A) :
    ∃ (Xo : Moduli (HostModel.hypDatum HostModel.host) (HostModel.level HostModel.host A hA))
      (k : IntermediateField ℚ ℂ) (R : Subalgebra k ℂ) (y : Sp R ⟶ Xo.X) (t : SAB HostModel.host (Sp R)),
      R.FG ∧ Nonempty (SABMap t Xo.univ.t y) := by
  obtain ⟨Xo, g, ty, FU, i, Pe, hP, k, P₀, v₀, PC, ψ, u₀, c, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, -⟩ :=
    hypotheses_of_curve h₁ h₂ hT hB hC (HostModel.hypDatum HostModel.host) (by simp) (HostModel.level HostModel.host A hA)
  obtain ⟨R, hR, -, y, t, m, -⟩ := h _ _ _ _ Xo g ty FU i Pe hP k a₁ a₂ P₀ v₀ a₃ a₄ PC ψ u₀ c a₅ a₆ a₇ a₈ a₉ b₁
    (fun _ => {0}) (fun _ => Set.finite_singleton _) ⊥ Subalgebra.fg_bot
  exact ⟨Xo, k, R, y, t, hR, ⟨m⟩⟩
end GlobalTheory.PureTypeModel
