-- Prove2me | solution 1 for GlobalTheory.LangWitt.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:19.395975+00:00
-- url     : https://prove2.me/submissions/b1e0bb99-e363-44bc-98ea-f79feddcf734

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
import Theorems.hex_b7.hex_50.Thm_GlobalTheory_LangWitt_constantCoeff_frobenius
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_LangWitt_constantCoeff_p
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_LangWitt_p_dvd_iff
import Theorems.hex_81.hex_f6.Thm_P2M_GlobalTheory_LangWitt_map_sub__7afcff6934a0
import Theorems.hex_af.hex_17.Thm_P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
import Theorems.hex_df.hex_69.Thm_GlobalTheory_PMonE_LangIsogenyConstruction_as_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
variable [IsAlgClosed k]
namespace GlobalTheory.LangWitt
theorem _root_.solution {d : ℕ} (N V E : Matrix (Fin d) (Fin d) (𝕎 k)) (hN : IsUnit N.det)
    (hV : IsUnit (V.map WittVector.constantCoeff).det) (n : ℕ)
    (hE : V.map WittVector.frobenius - N * V = ((p : 𝕎 k) ^ (n + 1)) • E) :
    ∃ Y E' : Matrix (Fin d) (Fin d) (𝕎 k),
      (V + (p : 𝕎 k) ^ (n + 1) • Y).map WittVector.frobenius - N * (V + (p : 𝕎 k) ^ (n + 1) • Y)
        = ((p : 𝕎 k) ^ (n + 2)) • E' := by
  classical
  set c : 𝕎 k →+* k := WittVector.constantCoeff with hc
  set φ : 𝕎 k →+* 𝕎 k := WittVector.frobenius with hφ
  have hcp : c (p : 𝕎 k) = 0 := constantCoeff_p
  have hcφ : ∀ A : Matrix (Fin d) (Fin d) (𝕎 k), (A.map φ).map c = (A.map c).map (frobenius k p) := by
    intro A; ext i j; exact constantCoeff_frobenius _
  have hmod : (V.map c).map (frobenius k p) = N.map c * V.map c := by
    have h1 := congrArg (fun A => A.map c) hE
    simp only [map_sub', Matrix.map_mul, hcφ] at h1
    rw [← sub_eq_zero, h1]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, hcp,
      Matrix.zero_apply]
    simp
  set Vb := V.map c
  set Nb := N.map c
  have hNb : IsUnit Nb.det := by
    show IsUnit (c.mapMatrix N).det
    rw [← RingHom.map_det]; exact hN.map c
  set Mb := Nb * Vb
  have hMb : IsUnit Mb.det := by rw [Matrix.det_mul]; exact hNb.mul hV
  set R := -(Mb⁻¹ * E.map c)
  choose z hz using fun i j => GlobalTheory.PMonE.LangIsogenyConstruction.as_root p hp.out.one_lt (R i j)
  set Z : Matrix (Fin d) (Fin d) k := Matrix.of z
  have hZ : Z.map (frobenius k p) - Z = R := by
    refine Matrix.ext fun i j => ?_
    simp [Z, frobenius_def, hz]
  set Y : Matrix (Fin d) (Fin d) (𝕎 k) := (Vb * Z).map (WittVector.teichmuller p)
  have hYc : Y.map c = Vb * Z := by
    refine Matrix.ext fun i j => ?_
    simp [Y, c, WittVector.teichmuller_coeff_zero]
  set G := E + Y.map φ - N * Y
  have hG : G.map c = 0 := by
    simp only [G, map_sub', map_add', Matrix.map_mul, hcφ, hYc, hmod]
    have : E.map c + Mb * Z.map (frobenius k p) - Nb * (Vb * Z)
        = E.map c + Mb * (Z.map (frobenius k p) - Z) := by
      simp only [Mb, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [this, hZ]
    simp only [R, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMb, Matrix.one_mul]
    abel
  have hGd : ∀ i j, (p : 𝕎 k) ∣ G i j := fun i j => by
    rw [p_dvd_iff]; exact congrFun (congrFun hG i) j
  choose E' hE' using hGd
  refine ⟨Y, Matrix.of E', ?_⟩
  have hexp : (V + (p : 𝕎 k) ^ (n + 1) • Y).map φ - N * (V + (p : 𝕎 k) ^ (n + 1) • Y)
      = (V.map φ - N * V) + (p : 𝕎 k) ^ (n + 1) • (Y.map φ - N * Y) := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.mul_add, Matrix.mul_smul, map_pow, map_natCast, φ]
    ring
  rw [hexp, hE]
  refine Matrix.ext fun i j => ?_
  have := hE' i j
  simp only [G, Matrix.add_apply, Matrix.sub_apply] at this
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.of_apply]
  linear_combination ((p : 𝕎 k) ^ (n + 1)) * this
end GlobalTheory.LangWitt
