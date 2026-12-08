-- Prove2me | solution 1 for GlobalTheory.CompHt.sum_bLie_mem_htLat_iff_of_pointOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:02:44.577619+00:00
-- url     : https://prove2.me/submissions/4fb103b6-8bc1-4e3c-96a8-b08128ba5863

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
import Theorems.hex_f3.hex_70.Thm_GlobalTheory_CompHt_sum_bLie_mem_htLat_of_pointOver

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
open GlobalTheory.KernelNoTorsion
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt
open IndepPoint
namespace GlobalTheory.CompHt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C ℝ≥0) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] [Algebra c.F C] [StarRing (𝓞 E)] (T : CDVR) (x₀ : Sp T.Fr ⟶ Xo.X) (k : T.Fr →+* C) (kO kO' : T.V →+* O) (P P' : Point p v O (𝓞 E)) (ψ : P.A.A.left ⟶ Xo.univ.t.G.left) (ψ' : P'.A.A.left ⟶ Xo.univ.t.G.left), PointOver P x₀ k kO ψ → PointOver P' x₀ k kO' ψ' → ∀ (τ : E →+* ℂ) (n : ℕ) (u : Fin n → (Sp (DualNumber C) ⟶ Xo.univ.t.G.left)) (x : Fin n → LieG P.Gt) (x' : Fin n → LieG P'.Gt), (∀ j, LieTie P ψ (x j) (u j)) → (∀ j, LieTie P' ψ' (x' j) (u j)) → ∀ a : Fin n → C, ∑ j, a j • P.bLie (x j) ∈ htLat c P τ ↔ ∑ j, a j • P'.bLie (x' j) ∈ htLat c P' τ := by
  intro E _ _ _ H Dw l Xo c p _ C _ _ _ v O _ _ _ _ _ _ _ _ _ T x₀ k kO kO' P P' ψ ψ' h h' τ n u x x' hx hx' a
  exact ⟨sum_bLie_mem_htLat_of_pointOver h h' τ hx hx' a, sum_bLie_mem_htLat_of_pointOver h' h τ hx' hx a⟩
end GlobalTheory.CompHt
