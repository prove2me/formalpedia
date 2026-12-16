-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_common_polRay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:04.547732+00:00
-- url     : https://prove2.me/submissions/8199d1dc-77b2-489d-b1aa-7d64dcae2a84

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationScaledMultipleStatement
import Definitions.hex_82.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRayEventually
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_T_polarization_scaled_multiple
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {I : Type} [Finite I] {R : I → Type} [∀ i, CommRing (R i)] {ω : ∀ i, R i →+* c.F} (C : ∀ i, Model Xo c (ω i)) (ψ φ : InvFun (𝓞 E)) (k : ℕ), (∀ i, PolRay ψ φ k (C i)) → ∃ bb N T₀ : ℕ, 0 < bb ∧ 0 < N ∧ ∀ T, T₀ ≤ T → ∀ i, ∃ BD : EffCartierData (C i).X, IsPol (comb (N * T) ψ bb φ) (N * T * k) (C i) BD := by
  intro E _ _ _ H D l Xo c I _ R _ ω C ψ φ k h
  classical
  haveI := Fintype.ofFinite I
  choose b N T0 hb hN hT using h
  refine ⟨∏ i, b i, (∏ i, b i) * ∏ i, N i, Finset.univ.sup T0, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => hb i
  · exact Nat.mul_pos (Finset.prod_pos fun i _ => hb i) (Finset.prod_pos fun i _ => hN i)
  · intro T hT' i
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    have hbb : (∏ j ∈ Finset.univ.erase i, b j) * b i = ∏ j, b j := Finset.prod_erase_mul _ _ hi
    have hNN : (∏ j ∈ Finset.univ.erase i, N j) * N i = ∏ j, N j := Finset.prod_erase_mul _ _ hi
    have hnb : 0 < ∏ j ∈ Finset.univ.erase i, b j := Finset.prod_pos fun j _ => hb j
    have hnN : 0 < ∏ j ∈ Finset.univ.erase i, N j := Finset.prod_pos fun j _ => hN j
    have hTi : T0 i ≤ b i * (∏ j ∈ Finset.univ.erase i, N j) * T := by
      have h1 : T0 i ≤ T := le_trans (Finset.le_sup hi) hT'
      have h2 : T ≤ b i * (∏ j ∈ Finset.univ.erase i, N j) * T :=
        Nat.le_mul_of_pos_left T (Nat.mul_pos (hb i) hnN)
      omega
    obtain ⟨BD, hBD⟩ := hT i _ hTi
    obtain ⟨BD', hBD'⟩ := GlobalTheory.T.polarization_scaled_multiple (C i) ψ φ (N i * (b i * (∏ j ∈ Finset.univ.erase i, N j) * T)) (b i)
      (N i * (b i * (∏ j ∈ Finset.univ.erase i, N j) * T) * k) (∏ j ∈ Finset.univ.erase i, b j) BD hnb hBD
    refine ⟨BD', ?_⟩
    have e1 : (∏ j ∈ Finset.univ.erase i, b j) * (N i * (b i * (∏ j ∈ Finset.univ.erase i, N j) * T)) =
        (∏ j, b j) * (∏ j, N j) * T := by rw [← hbb, ← hNN]; ring
    have e3 : (∏ j ∈ Finset.univ.erase i, b j) * (N i * (b i * (∏ j ∈ Finset.univ.erase i, N j) * T) * k) =
        (∏ j, b j) * (∏ j, N j) * T * k := by rw [← hbb, ← hNN]; ring
    rw [e1, hbb, e3] at hBD'
    exact hBD'
end GlobalTheory.TorRef
