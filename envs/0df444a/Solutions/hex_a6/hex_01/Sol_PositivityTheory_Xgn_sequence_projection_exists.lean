-- Prove2me | solution 1 for PositivityTheory.Xgn.sequence_projection_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:30.746489+00:00
-- url     : https://prove2.me/submissions/c0484639-e8d8-4da3-8d26-960ed5f943d2

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
import Theorems.hex_ef.hex_78.Thm_PositivityTheory_Xgn_SequenceProjection_proj_of_loc
import Theorems.hex_b2.hex_79.Thm_PositivityTheory_Xgn_SequenceProjection_loc_of_proj
import Theorems.hex_5e.hex_98.Thm_PositivityTheory_Xgn_SequenceProjection_proj_of_frame
import Theorems.hex_ee.hex_b6.Thm_P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739
import Theorems.hex_18.hex_b1.Thm_PositivityTheory_Xgn_SequenceProjection_omHT_proj
import Theorems.hex_01.hex_09.Thm_PositivityTheory_Xgn_SequenceProjection_span_eq_of_notMem
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_b1.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_exists_different_mul_dualInt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f2.hex_47.Thm_PositivityTheory_Xgn_SequenceDifferentials_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory.Xgn.SequenceProjection
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) → 0 < D.p + D.q → ∀ (p : ℕ) [Fact p.Prime], p ∈ S → HT.HTFree 𝔐 p → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω] (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω], ∀ (G : GenTors 𝔐 p) (c' : ∀ k, J k), mseg y c' ≠ 0 → ∀ (P : ChartPack G O c'), IsNoetherianRing (CR O y c') → (∀ 𝔮 : Ideal (CR O y c'), 𝔮.IsPrime → ∃ q : Cpt 𝔐.ξ, InChart 𝔐.ξ (mseg y) c' q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt 𝔐.ξ q) ∧ ∀ x : Ω, x ∈ regAt 𝔐.ξ q ↔ ∃ u v : CR O y c', v ∉ 𝔮 ∧ x * (v : Ω) = (u : Ω)) → (∀ q : Cpt 𝔐.ξ, InChart 𝔐.ξ (mseg y) c' q → (∀ o : O, algebraMap O Ω o ∈ regAt 𝔐.ξ q) → HT.omP 𝔐 p q = Submodule.span (regAt 𝔐.ξ q) (P.Dh.om' : Set (Module.Dual Ω 𝔐.Li))) → Module.Projective (CR O y c') P.Dh.om' ∧ ∀ t : CMType H ⊕ CMType H, ∀ σ : E →+* Ω, (∀ a : 𝓞 E, σ (a : E) = 𝔐.emb t a) → Module.Projective (CR O y c') (P.Dh.omHT σ) := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ _ J _ y 𝔐 d _ _ p _ _ hfree hp A _ _ _ m _ hm O _ _ _ _ _ _ _ G c' _ P
    hN hpt hloc
  have hinj : Function.Injective (algebraMap (CR O y c') Ω) := Subtype.val_injective
  have h1 : Module.Projective (CR O y c') P.Dh.om' := by
    refine proj_of_loc hinj _ (by
      haveI := isNoetherian_of_fg_of_noetherian _ P.Dh.om_lat.fg
      exact isNoetherian_submodule.1 this _ (om'_le P.Dh)) fun 𝔮 h𝔮 => ?_
    by_cases hq : (p : CR O y c') ∈ 𝔮
    · obtain ⟨q, hc, hO, hr⟩ := hpt 𝔮 h𝔮
      have hf : InFibre 𝔐.ξ p q := by
        rintro ⟨h0, -, hi⟩
        obtain ⟨u, v, hv, e⟩ := (hr _).1 hi
        apply hv
        have : v = (p : CR O y c') * u := by
          apply Subtype.ext
          have e1 : (((p : CR O y c') * u : CR O y c') : Ω) = (p : Ω) * (u : Ω) := by simp
          rw [e1, ← e, ← _root_.mul_assoc, mul_inv_cancel₀ h0, _root_.one_mul]
        rw [this]
        exact 𝔮.mul_mem_right _ hq
      obtain ⟨U, hU, b, -, hb⟩ := hfree.1 q hf
      obtain ⟨hli, hsp⟩ := hb q hf hU
      exact proj_of_frame (regAt 𝔐.ξ q) (locAt Ω 𝔮) hr _ b hli (hsp.symm.trans (hloc q hc hO))
    · rw [span_eq_of_notMem P.Dh hinj 𝔮 hq]
      haveI := P.Dh.om_proj
      exact loc_of_proj hinj _ 𝔮
  refine ⟨h1, fun t σ _ => omHT_proj P.Dh σ fun k => ?_⟩
  obtain ⟨hint, x, hx, o, ho⟩ := PositivityTheory.Xgn.SequenceDifferentials.main E Ω p hp A m hm O σ
  obtain ⟨z, hz⟩ := HT.exists_different_mul_dualInt E x hx k
  obtain ⟨o', ho'⟩ := hint z
  refine ⟨algebraMap O _ (o * o'), ?_⟩
  rw [← IsScalarTower.algebraMap_apply, map_mul, ho', hz, map_mul, ← _root_.mul_assoc, ho, _root_.one_mul]
end PositivityTheory.Xgn
