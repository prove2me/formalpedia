-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph.exists_inChart_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:05:50.765221+00:00
-- url     : https://prove2.me/submissions/83482677-f9cc-481a-bf1b-49f0d3612062

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_83.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChart
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_e6.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetT
import Definitions.hex_9e.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeDeterminant
import Theorems.hex_98.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_det_mul_expand
import Theorems.hex_35.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_exists_unitAt_of_sum
import Theorems.hex_e5.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Graph_det_mem_subring
import Theorems.hex_ca.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_twist_left_inverse
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
theorem _root_.solution (hg : IsCptGen ξ) {κ : Type} (x : κ → Ω) (L : Lat ξ E) {m n r : ℕ}
    (V : Submodule Ω E) (φ : Fin n → Module.Dual Ω E) (b : Fin r → E) (hv : L.IsVB r V)
    (hT : IsTwistGen ξ x L m φ) (hs : Submodule.span Ω (Set.range b) = V) (p : Cpt ξ) (c : κ)
    (hc : InChart ξ x c p) :
    ∃ J : Fin r → Fin n, InChart ξ
      (fun J : Fin r → Fin n => ((Matrix.of fun j l => φ j (b l) : Matrix (Fin n) (Fin r) Ω).submatrix J id).det)
      J p := by
  classical
  obtain ⟨U, hpU, β, hβs, hfr⟩ := hv p (Set.mem_univ _)
  have hfrp := hfr p (Set.mem_univ _) hpU
  obtain ⟨B, hBr, hCr, hBC⟩ := GlobalTheory.CompanionTheory.Ar.FlagBun.twist_left_inverse X Ω ξ E κ x L m n r φ hT p c hc β hfrp
  set C : Matrix (Fin n) (Fin r) Ω := Matrix.of (fun j a => φ j (β a) / x c ^ m) with hC
  set A : Matrix (Fin n) (Fin r) Ω := Matrix.of fun j l => φ j (b l) with hA
  have hxm : x c ^ m ≠ 0 := pow_ne_zero _ hc.1

  have hβ : ∀ a, ∃ t : Fin r → Ω, ∑ l, t l • b l = β a := fun a => by
    have : β a ∈ Submodule.span Ω (Set.range b) := by
      rw [hs, ← hβs]
      exact Submodule.subset_span ⟨a, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun Ω).1 this
  choose T hTb using hβ
  set T' : Matrix (Fin r) (Fin r) Ω := Matrix.of T with hT'
  have hAC : ∀ J : Fin r → Fin n, (A.submatrix J id).det * T'.det = (x c ^ m) ^ r * (C.submatrix J id).det := by
    intro J
    have e : A.submatrix J id * T'ᵀ = (x c ^ m) • C.submatrix J id := by
      ext i a
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id, Matrix.smul_apply,
        smul_eq_mul, hA, hC, hT', Matrix.of_apply]
      rw [mul_div_cancel₀ _ hxm, ← hTb a, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have := congrArg Matrix.det e
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at this
  have hdreg : ∀ J : Fin r → Fin n, (C.submatrix J id).det ∈ regAt ξ p := fun J =>
    det_mem_subring _ fun i a => hCr _ _
  have hsum := det_mul_expand B C
  rw [hBC, Matrix.det_one] at hsum
  obtain ⟨J, -, hu⟩ := exists_unitAt_of_sum hg p Finset.univ
    (fun f : Fin r → Fin n => (∏ i, B i (f i)) * (C.submatrix f id).det)
    (fun f _ => mul_mem (prod_mem fun i _ => hBr _ _) (hdreg f)) hsum.symm
  have hd0 : (C.submatrix J id).det ≠ 0 := right_ne_zero_of_mul hu.1
  have hPr : (∏ i, B i (J i)) ∈ regAt ξ p := prod_mem fun i _ => hBr _ _
  have hdinv : (C.submatrix J id).det⁻¹ ∈ regAt ξ p := by
    have e : (C.submatrix J id).det⁻¹ =
        (∏ i, B i (J i)) * ((∏ i, B i (J i)) * (C.submatrix J id).det)⁻¹ := by
      have := left_ne_zero_of_mul hu.1
      field_simp
    rw [e]
    exact mul_mem hPr hu.2.2
  have h0 : (A.submatrix J id).det * T'.det ≠ 0 := by
    rw [hAC J]
    exact mul_ne_zero (pow_ne_zero _ hxm) hd0
  have hz0 : (A.submatrix J id).det ≠ 0 := left_ne_zero_of_mul h0
  have ht0 : T'.det ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨J, hz0, fun J' => ?_⟩
  have e : (A.submatrix J' id).det / (A.submatrix J id).det =
      (C.submatrix J' id).det * (C.submatrix J id).det⁻¹ := by
    have e1 := hAC J
    have e2 := hAC J'
    have hw : (x c ^ m) ^ r ≠ 0 := pow_ne_zero _ hxm
    rw [← eq_div_iff ht0] at e1 e2
    rw [e1, e2]
    field_simp
  show (A.submatrix J' id).det / (A.submatrix J id).det ∈ regAt ξ p
  rw [e]
  exact mul_mem (hdreg J') hdinv
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Graph
