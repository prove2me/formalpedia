-- Prove2me | solution 1 for GlobalTheory.GermJets.exists_jet_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:09.065114+00:00
-- url     : https://prove2.me/submissions/129bc39c-3f90-4808-a418-22589b884a2e

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Theorems.hex_9d.hex_a8.Thm_GlobalTheory_JetSer_fnVal_specMap
import Theorems.hex_bf.hex_e3.Thm_GlobalTheory_JetSer_toJet_X
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermJets
namespace GlobalTheory.GermJets
theorem _root_.solution (hrep : JetSer.RepSt) {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    {d : ℕ} {x : JetSer.Fam G (Fin d)} (hx : Chart.IsUnivChart G d x) (n : ℕ) :
    ∃ ψ : Chart.JetR R (Fin d) n →ₐ[R] Chart.JetR R (Fin 1 × Fin d) n, Function.Surjective ψ ∧
      ∀ (U : G.left.Opens), ⊤ ≤ (x n).left ⁻¹ᵁ U → ∀ (f : Γ(G.left, U)) (S : Germ.PS R 1 d), JetSer.IsSer1 x U f S →
        JetSer.toJet n S = ψ (JetSer.fnVal (x n).left U f) := by
  obtain ⟨h1, -⟩ := hrep R G d x hx (Fin 1 × Fin d)
  obtain ⟨y, hy, -⟩ := h1 (Germ.pt R (n := 1) d 0) (TB.WickVanishing.gp_pt 0)
  obtain ⟨ψ, hψ, e⟩ := hy.2 n
  refine ⟨ψ, fun w => ?_, fun U hU f S hS => ?_⟩
  · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective w
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap R _ a, ψ.commutes a⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨i₀, i⟩ := i
      obtain rfl : i₀ = 0 := Subsingleton.elim _ _
      exact ⟨a * Chart.zR n i, by rw [map_mul, map_mul, ha, hψ]; exact congrArg _ (JetSer.toJet_X n _)⟩
  · have hs := (hS 1 _ y hy n).2
    have e' : Germ.ev (n := 1) ![Germ.pt R (n := 1) d 0] S = S := by
      have : (![Germ.pt R d 0] : Fin 1 → Germ.Pt R 1 d) = fun j => Germ.pt R d j := by
        funext j; fin_cases j; rfl
      rw [this]
      unfold Germ.ev
      exact congrFun MvPowerSeries.subst_self S
    rw [e'] at hs
    refine hs.symm.trans ?_
    beta_reduce
    rw [e]
    exact JetSer.fnVal_specMap ψ.toRingHom (x n).left U hU f
end GlobalTheory.GermJets
