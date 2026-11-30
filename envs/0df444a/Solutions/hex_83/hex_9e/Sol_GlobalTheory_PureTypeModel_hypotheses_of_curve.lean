-- Prove2me | solution 1 for GlobalTheory.PureTypeModel.hypotheses_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:34:32.072265+00:00
-- url     : https://prove2.me/submissions/60cf1304-626e-45a5-bb14-408ce0d3990c

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Theorems.hex_80.hex_57.Thm_GlobalTheory_PureTypeModel_exists_isTypeFn
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_PeriodNonempty_exists_isPeriod
import Theorems.hex_40.hex_38.Thm_GlobalTheory_PureType_hypotheses_inhabited
import Theorems.hex_44.hex_18.Thm_GlobalTheory_exists_quadraticField_sq_eq_neg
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureTypeModel
theorem _root_.solution (h₁ : N1ab) (h₂ : N1c) (hT : ThetaUnifAV) (hB : Out.PolBaseChangeSt) (hC : CMCurve)
    (D : Datum H) (hD : 1 ≤ D.p + D.q) (l : Level H) :
    ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
      (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (_ : IsPeriod (FU.Di i) ty Pe) (k : IntermediateField ℚ ℂ)
      (P₀ : Out.PolAV (Sp k)) (v₀ : epsR k ⟶ P₀.A) (PC : Out.PolAV (Sp ℂ)) (ψ : PC.A.left ⟶ P₀.A.left)
      (u₀ : HolUnif PC.A PC.L PC.g) (c : ℂ),
      KA l ≤ k ∧ FiniteDimensional ℚ k ∧ P₀.g = 1 ∧ IsTangent v₀ ∧ PC.g = 1 ∧
      IsGrpPullback PC.A P₀.A (spMap (algebraMap k ℂ)) ψ ∧ LBIso PC.L (P₀.L.pull ψ) ∧ IsThetaUnif u₀ ∧ c ≠ 0 ∧
      IsQuadLattice u₀.Λ H.d c ∧
      ∃ (M : IntermediateField ℚ ℂ) (P : Out.PolAV (Sp (𝓞 M))) (v : epsR (𝓞 M) ⟶ P.A) (f : 𝓞 M →+* k)
        (π : P₀.A.left ⟶ P.A.left), IsLieBasis ![v] ∧ IsGrpPullback P₀.A P.A (spMap f) π ∧ IsVecOver f π v v₀ := by
  have hm := H.d_mod
  obtain ⟨K, _, h2, hr⟩ := exists_quadraticField_sq_eq_neg (d := H.d) (by omega)
  obtain ⟨M, _, w, P, v, hw, hg, hv, -, hΛ, -⟩ := hC H.d (by omega) H.d_prime.squarefree (by omega) K h2 hr
  obtain ⟨Xo, g, ty, FU, i, Pe, hP, k, P₀, v₀, PC, ψ, u₀, c, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, ⟨f, π, b₂, b₃⟩, -⟩ :=
    hypotheses_inhabited h₁ h₂ hT hB
      (fun D => ⟨exists_isTypeFn H D.p D.q, fun g ty h => PeriodNonempty.exists_isPeriod E H D g ty h⟩) M P hg v (hv.1 0)
      (fun PC ψ u e h hL _ => by
        obtain ⟨c, -, hc⟩ := hΛ PC ψ ⟨e.trans hg.symm, h, LBIso.symm hL⟩ u
        exact ⟨c, fun z => by rw [hc z, hw]⟩) D hD l
  exact ⟨Xo, g, ty, FU, i, Pe, hP, k, P₀, v₀, PC, ψ, u₀, c, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, M, P, v, f, π, hv, b₂, b₃⟩
end GlobalTheory.PureTypeModel
