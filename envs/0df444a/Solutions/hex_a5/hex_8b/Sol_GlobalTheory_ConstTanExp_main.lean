-- Prove2me | solution 1 for GlobalTheory.ConstTanExp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:17:12.292626+00:00
-- url     : https://prove2.me/submissions/b894559b-bc0a-4fee-954e-52c7eb6dc1e7

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_e3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToUnitCompLeft
import Definitions.hex_62.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentValueEqJetConstantExpansion
import Theorems.hex_f7.hex_e3.Thm_GlobalTheory_ConstTanExp_approx
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_ConstTanExp_exists_charts
import Theorems.hex_69.hex_08.Thm_GlobalTheory_ConstTanExp_isUnit_frame
import Theorems.hex_8d.hex_ab.Thm_GlobalTheory_ConstTanExp_differentiable_term
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_ConstTanExp_exists_eq_mul_pow
import Theorems.hex_ff.hex_29.Thm_GlobalTheory_AnArc_differentiable_term
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_33.hex_35.Thm_GlobalTheory_ConstTan_IsJet_const_mul
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_a9.hex_f0.Thm_GlobalTheory_ConstTan_isAdicComplete_idealEps
import Theorems.hex_53.hex_43.Thm_GlobalTheory_ConstTan_isJet_C
import Theorems.hex_02.hex_0f.Thm_GlobalTheory_ConstTan_isJet_of_approx
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_86.hex_06.Thm_GlobalTheory_ConstTerm_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_FormalValue_eq_of_forall_mk_eq
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_FormalValue_isUnit_valR
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan
open GlobalTheory GlobalTheory.ConstTanExp
namespace GlobalTheory.ConstTanExp
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (b : O →+* ℂ) (a : ArcIn D l β ℂ b) (χ : Sp ℂ⟦X⟧ ⟶ Y.X) (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := ℂ)) PowerSeries.X χ) (Λ : GtAn a) (Ξ : ConstPts W Λ) (g₁ : Out.GtPt W.P.D.toPre (epsR ℂ⟦X⟧)) (v : Sp (DualNumber ℂ⟦X⟧) ⟶ W.t.G.left) (z : Λ.A.V) (jL : W.P.U.LG.L.ι) (jM : W.P.D.toPre.P.L.ι) (ω φ₁ τ : DualNumber ℂ⟦X⟧) (j : ℕ) (σ : Out.H0 W.P.U.LG.L j), FormalValue.IsFormalPt W.P.U.toUnifPre idealEps g₁ v → ⊤ ≤ v ⁻¹ᵁ W.P.U.LG.L.U jL → ⊤ ≤ FormalValue.basePt g₁ ⁻¹ᵁ W.P.D.toPre.P.L.U jM → IsUnit ω → IsUnit τ → ω * τ = (FormalValue.tau W.P.U.toUnifPre idealEps v jL jM).val * φ₁ → (∀ (α : Λ.A.X) (s₀ : a.D₀.SecB j (Λ.ε α)) (f : W.P.D.toPre.SecB j (W.e (Λ.ε α))) (r : ℂ⟦X⟧) jf jt, IsConstMul W j (Λ.ε α) s₀ f r → FormalValue.CohCharts g₁ (W.e (Λ.ε α)) jM jf jt → ω ^ j * (FormalValue.famVal g₁ f jf * FormalValue.coordVal g₁ (W.e (Λ.ε α)) jt) = TrivSqZeroExt.inl r * constEps (jet (fun u : Λ.A.V => Λ.fn j α s₀ u.2 * eTwoPi (u.1 α)) z) * φ₁ ^ j) → HasConstExp W σ → ∃ (x : Λ.A.V → ℂ⟦X⟧) (y : DualNumber ℂ⟦X⟧), IsJet x z y ∧ (∀ u k, ⊤ ≤ (Ξ.x u).left ⁻¹ᵁ W.P.U.LG.L.U k → FormalValue.secVal W.P.U.toUnifPre σ (Ξ.x u).left k = x u * Ξ.τ u k ^ j) ∧ FormalValue.secVal W.P.U.toUnifPre σ v jL = y * τ ^ j := by
  intro h₁ h₂ E _ _ _ H _ D l Xo c O _ β Y _ _ b a χ W Λ Ξ g₁ v z jL jM ω φ₁ τ j σ hv hL hM hω hτ e₁ hB ⟨f, hf, hs⟩
  have hJ : (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧) = Ideal.span {PowerSeries.X} := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
  haveI : IsAdicComplete ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ℂ⟦X⟧ := by
    rw [hJ]; infer_instance
  haveI := isAdicComplete_idealEps
  haveI := isLocalRing_dual ℂ⟦X⟧
  choose s₀ r hs using fun α : Λ.A.X => hs (Λ.ε α)
  choose F hF using fun e => approx W.P.U.toUnifPre (hf e) (Λ.ε.trans W.e).toEquiv
  have key : ∀ e u k p, ⊤ ≤ (Ξ.x u).left ⁻¹ᵁ W.P.U.LG.L.U k →
      FormalValue.secVal W.P.U.toUnifPre σ (Ξ.x u).left k = p * Ξ.τ u k ^ j →
      p - ∑ α ∈ F e, r α * PowerSeries.C (Λ.fn j α (s₀ α) u.2 * eTwoPi (u.1 α)) ∈
        (Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧) ^ (e + 1) := by
    intro e u k p hk hp
    obtain ⟨iM, i₀, hi, -⟩ := exists_charts Ξ u
    refine hF e _ _ _ (Ξ.g u) _ (Ξ.x_fm u) k iM hk (fun y hy => (hi hy).2) _ _ _ p _
      (FormalValue.isUnit_valR (A := ℂ⟦X⟧) (Ξ.g u).b.left _ hi (W.w.s (fun _ => i₀, iM)))
      (isUnit_frame Ξ u k hk) (Ξ.τ_eq u k iM i₀ hk hi) (fun α jf jt hc => ?_) hp
    refine (ConstTerm.main h₁ h₂ E H D l Xo c O β Y b a χ W Λ Ξ j α (s₀ α) _ (r α) (hs α) u iM i₀ jf jt hc hi).trans ?_
    rw [map_mul, map_pow, _root_.mul_assoc]
  have hk : ∀ u, ∃ k, ⊤ ≤ (Ξ.x u).left ⁻¹ᵁ W.P.U.LG.L.U k := fun u => by
    obtain ⟨k, hk⟩ := exists_chart W.P.U.LG.isLB ((show Sp ℂ⟦X⟧ ⟶ _ from (Ξ.x u).left) (cpt ℂ⟦X⟧))
    exact ⟨k, (top_le_iff_cpt _ _).2 hk⟩
  choose k hk using hk
  choose x hx using fun u => exists_eq_mul_pow (FormalValue.secVal W.P.U.toUnifPre σ (Ξ.x u).left (k u))
    (isUnit_frame Ξ u (k u) (hk u)) j
  obtain ⟨y, hy⟩ := exists_eq_mul_pow (FormalValue.secVal W.P.U.toUnifPre σ v jL) hτ j
  refine ⟨x, y, isJet_of_approx fun e => ⟨_, _, IsJet.sum (F e) fun α _ =>
    (isJet_C (differentiable_term j α (s₀ α) 0) z).const_mul (r α), fun u => ?_, ?_⟩, fun u k' hk' => ?_, hy⟩
  · have := key e u _ _ (hk u) (hx u)
    rwa [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  · exact hF e _ _ _ g₁ v hv jL jM hL hM ω τ φ₁ y _ hω hτ e₁ (fun α jf jt hc => hB α (s₀ α) _ (r α) jf jt (hs α) hc) hy
  · obtain ⟨p, hp⟩ := exists_eq_mul_pow (FormalValue.secVal W.P.U.toUnifPre σ (Ξ.x u).left k')
      (isUnit_frame Ξ u k' hk') j
    rw [hp]
    refine congrArg (· * _) (FormalValue.eq_of_forall_mk_eq
      ((Ideal.span {(PowerSeries.X : ℂ⟦X⟧)}).map (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) fun e => ?_)
    exact (Ideal.Quotient.eq.2 (key e u _ _ hk' hp)).trans (Ideal.Quotient.eq.2 (key e u _ _ (hk u) (hx u))).symm
end GlobalTheory.ConstTanExp
