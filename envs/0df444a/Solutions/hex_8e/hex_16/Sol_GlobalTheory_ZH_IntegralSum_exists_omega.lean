-- Prove2me | solution 1 for GlobalTheory.ZH.IntegralSum.exists_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:47:45.766599+00:00
-- url     : https://prove2.me/submissions/eb6929f3-d23e-491e-a1b9-e2379bdc6823

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_84.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
import Theorems.hex_ed.hex_5a.Thm_GlobalTheory_ZH_IntegralSum_norm_eq_one_of_isUnit
import Theorems.hex_c6.hex_39.Thm_P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff
import Theorems.hex_00.hex_4c.Thm_GlobalTheory_ZH_IntegralSum_factor_wVal
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_FormalValue_factor_wVal
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_FormalValue_isUnit_valR
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_T_testField_finite_over_padic
import Theorems.hex_f0.hex_74.Thm_GlobalTheory_ZH_IntegralSum_exists_finite_values
import Theorems.hex_4d.hex_26.Thm_GlobalTheory_ZH_IntegralSum_exists_lift_valR
import Theorems.hex_a4.hex_83.Thm_GlobalTheory_ZH_IntegralSum_exists_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology ReciprocityTheory.ChartRestriction.G.DVR
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
variable (c : Sp (OO p) ⟶ u.G.left) (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left)
  (ce : ∀ e, Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
  (hce : ∀ e, ce e ≫ fGl (IsLocalRing.maximalIdeal u.V) u.G e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ c)
  (hbe : ∀ e, ce e ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀)
  {jL : u.U.LG.L.ι} {jM : u.D.toPre.P.L.ι} (hL : ⊤ ≤ c ⁻¹ᵁ u.U.LG.L.U jL) (hM : ⊤ ≤ b₀ ⁻¹ᵁ u.D.toPre.P.L.U jM)
include hce hbe hL hM
namespace GlobalTheory.ZH.IntegralSum
theorem _root_.solution [ArithBase o Ω] (hc : c ≫ u.G.hom = spMap u.j) : ∃ (ω : PadicAlgCl p) (ωe : ℕ → OO p), ω ≠ 0 ∧
    Tendsto (fun e => (ωe e : PadicAlgCl p)) atTop (𝓝 ω) ∧
    ∀ e, Ideal.Quotient.mk (u.lev e) (ωe e) = wVal u.U.toUnifPre e (ce e) jL jM := by
  obtain ⟨-, -, -, K₀, hK₀, hK₀'⟩ := GlobalTheory.T.testField_finite_over_padic o Ω S ρ p y₀ u
  have := u.U.smooth
  obtain ⟨K, hK, hval⟩ := exists_finite_values u.j K₀ (fun x => by
    show _ ∈ (K₀ : Set (PadicAlgCl p))
    rw [hK₀']; exact ⟨_, rfl⟩) u.G.hom c hc
  have hcl : ∀ e, IsClosedImmersion (fGl (IsLocalRing.maximalIdeal u.V) u.G e) := fun e =>
    haveI : IsClosedImmersion (thick u.V (IsLocalRing.maximalIdeal u.V) e) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    inferInstanceAs (IsClosedImmersion (pullback.fst u.G.hom (thick u.V (IsLocalRing.maximalIdeal u.V) e)))
  choose U' f' hU' hf' using fun e => exists_lift_valR (Ideal.Quotient.mk (u.lev e)) _ c (ce e) (hce e) _
    (top_le_wchart' u c b₀ ce hce hbe hL hM e) ((u.U.w e).s (fun _ => jM, fun _ => jL)).val
  have hw : ∀ e, Ideal.Quotient.mk (u.lev e) (valR c (U' e) (f' e)) = wVal u.U.toUnifPre e (ce e) jL jM := hf'
  obtain ⟨r, h0, h1, h2⟩ := exists_lev_norm u
  obtain ⟨ω, hω⟩ := exists_tendsto K h1 (fun e => (valR c (U' e) (f' e) : OO p)) (fun e => hval _ (hU' e) _)
    fun e => h2 e (valR c (U' (e + 1)) (f' (e + 1)) - valR c (U' e) (f' e)) (by
      rw [← Ideal.Quotient.eq, hw e, ← factor_wVal u c b₀ ce hce hbe hL hM e, ← hw (e + 1),
        Ideal.Quotient.factor_mk])
  refine ⟨ω, _, fun h => ?_, hω, hw⟩
  have h3 := hω.norm
  have h4 : ∀ e, ‖((valR c (U' e) (f' e) : OO p) : PadicAlgCl p)‖ = 1 := fun e =>
    norm_eq_one_of_isUnit u (e := e) (by
      rw [hw]; exact isUnit_valR _ _ (top_le_wchart' u c b₀ ce hce hbe hL hM e) _)
  simp only [h4, h, norm_zero] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)
end GlobalTheory.ZH.IntegralSum
