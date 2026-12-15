-- Prove2me | solution 1 for GlobalTheory.MumfordChart.HasChartOf.exists_isToricChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:48.977514+00:00
-- url     : https://prove2.me/submissions/0b5c4043-d99a-4fb2-9384-e738629d0f62

import Mathlib
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Theorems.hex_c2.hex_2a.Thm_GlobalTheory_MumfordChart_level_ne_zero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_25.hex_9d.Thm_GlobalTheory_FlatTors_torsionIso_holds
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_MumfordChart_admissibleBase_chartRing
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_04.hex_0a.Thm_GlobalTheory_PolFan_IsCone_isPartOfBasis_level
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_ZH_TestFib_level_ne_zero
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.MumfordChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {φ : InvFun (𝓞 E)} {Z : Model Xo c β} {BD : EffCartierData Z.X} {d : ℕ} {x : gen Z}
namespace GlobalTheory.MumfordChart
namespace HasChartOf
theorem _root_.solution (h : HasChartOf φ Z BD d x) :
    ∃ (k : Type) (_ : Field k) (m e : ℕ) (ξ : Sp (ChartRing k m e) ⟶ gen Z) (t : SAB H (Sp (ChartRing k m e)))
      (P : PELUnif (maximalIdeal (ChartRing k m e)) t) (γ : Fin m → levelForms H l.M' P.D.toPre.X)
      (δ : Fin m → LinearMap.BilinForm ℤ P.D.toPre.X) (a : Fin m → ℕ),
      ξ (closedPoint _) = x ∧ IsToricChart Z ξ P γ ∧ Module.finrank (𝓞 E) P.D.toPre.X ≤ min D.p D.q ∧
      IsCone H.bar φ δ ∧ (∀ i, (γ i : LinearMap.BilinForm ℤ P.D.toPre.X) = (l.M' : ℤ) • δ i) ∧
      (∀ i, (a i : ℝ) = d * φ.evalZ (γ i : LinearMap.BilinForm ℤ P.D.toPre.X)) ∧
      idlAlong BD.idealSheaf (ξ ≫ genι Z) = Ideal.span {∏ i, bdParam k m e i ^ a i} := by
  obtain ⟨k, _, m, e, ξ, t, P, γ, δ, a, hx, h₁, h₂, h₃, h₄, h₅, h₀, h₆, h₇, h₈⟩ := h
  have : CharZero (ChartRing k m e) :=
    (Spec.preimage (ξ ≫ genStr Z)).hom.charZero_iff (RingHom.injective _) |>.1 inferInstance
  exact ⟨k, _, m, e, ξ, t, P, γ, δ, a, hx, ⟨h₁, h₂, h₃, h₄,
    GlobalTheory.FlatTors.torsionIso_holds E H _ _ (admissibleBase_chartRing k m e) t P, h₅,
    h₆.isPartOfBasis_level (level_ne_zero l) h₇⟩, h₀, h₆, h₇, h₈⟩
end HasChartOf
end GlobalTheory.MumfordChart
