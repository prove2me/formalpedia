-- Prove2me | solution 2 for GlobalTheory.LKDef.DRel.cent_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:33:52.873158+00:00
-- url     : https://prove2.me/submissions/06fe096c-1094-4233-ae54-e43fcd5a2ef1

import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq

set_option autoImplicit false
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKDef.DRel
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

private theorem drel_key (y v : G.Cˣ) (β : G.C) (s : ℚ) :
    ((y * v * y⁻¹ : G.Cˣ) : G.C) * (algebraMap ℚ G.C s * (y * β * sh G y)) * sh G ((y * v * y⁻¹ : G.Cˣ) : G.C) =
      algebraMap ℚ G.C s * (y * ((v : G.C) * β * sh G v) * sh G y) := by
  have hstar : sh G y * sh G ((y⁻¹ : G.Cˣ) : G.C) = 1 := by
    unfold sh
    rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one]
  have hcancel (z : G.C) : sh G y * (sh G ((y⁻¹ : G.Cˣ) : G.C) * z) = z := by
    rw [← mul_assoc, hstar, one_mul]
  have hm (a b : G.C) : sh G (a * b) = sh G b * sh G a := by
    simp only [sh, map_mul, MulOpposite.unop_mul]
  simp only [Units.val_mul, hm, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
    mul_assoc, Units.inv_mul_cancel_left, hcancel]

private theorem drel_scal (y : G.Cˣ) (β : G.C) (s u : ℚ) :
    algebraMap ℚ G.C u * (algebraMap ℚ G.C s * (y * β * sh G y)) =
      algebraMap ℚ G.C s * (y * (algebraMap ℚ G.C u * β) * sh G y) := by
  simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_comm u s]

private theorem drel_mem_of (P Q : DPair G) (y : G.Cˣ) (s : ℚ) (hβ : (Q.β : G.C) = algebraMap ℚ G.C s * (y * P.β * sh G y))
    (hγ : Q.γ = y * P.γ * y⁻¹) (v : G.Cˣ × ℚˣ) (hv : v ∈ P.cent) : cj y v ∈ Q.cent := by
  obtain ⟨hcomm, hsim⟩ := hv
  change v.1 * P.γ = P.γ * v.1 at hcomm
  change (v.1 : G.C) * P.β * sh G v.1 = algebraMap ℚ G.C v.2 * P.β at hsim
  constructor
  · change MulAut.conj y v.1 * Q.γ = Q.γ * MulAut.conj y v.1
    change Q.γ = MulAut.conj y P.γ at hγ
    rw [hγ, ← map_mul, ← map_mul, hcomm]
  · change ((y * v.1 * y⁻¹ : G.Cˣ) : G.C) * Q.β * sh G (y * v.1 * y⁻¹ : G.Cˣ) =
        algebraMap ℚ G.C v.2 * Q.β
    rw [hβ, drel_key y v.1 P.β s, hsim, drel_scal y P.β s (v.2 : ℚ)]

private theorem drel_cancel (y : G.Cˣ) (X Z : G.C) (s : ℚ) (hs : s ≠ 0)
    (h : algebraMap ℚ G.C s * (y * X * sh G y) = algebraMap ℚ G.C s * (y * Z * sh G y)) : X = Z := by
  have hs' := (isUnit_iff_ne_zero.mpr hs).map (algebraMap ℚ G.C)
  have h₁ := hs'.mul_right_inj.mp h
  have hstar : sh G y * sh G ((y⁻¹ : G.Cˣ) : G.C) = 1 := by
    unfold sh
    rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one]
  have h₂ := congrArg (fun b : G.C => b * sh G ((y⁻¹ : G.Cˣ) : G.C)) h₁
  exact y.mul_right_inj.mp (by simpa only [mul_assoc, hstar, mul_one] using h₂)

private theorem drel_mem_back (P Q : DPair G) (y : G.Cˣ) (s : ℚ) (hs : s ≠ 0)
    (hβ : (Q.β : G.C) = algebraMap ℚ G.C s * (y * P.β * sh G y))
    (hγ : Q.γ = y * P.γ * y⁻¹) (w : G.Cˣ × ℚˣ) (hw : w ∈ Q.cent) : (cj y).symm w ∈ P.cent := by
  obtain ⟨v, rfl⟩ := (cj y).surjective w
  rw [MulEquiv.symm_apply_apply]
  obtain ⟨hcomm, hsim⟩ := hw
  change MulAut.conj y v.1 * Q.γ = Q.γ * MulAut.conj y v.1 at hcomm
  change Q.γ = MulAut.conj y P.γ at hγ
  change ((y * v.1 * y⁻¹ : G.Cˣ) : G.C) * Q.β * sh G (y * v.1 * y⁻¹ : G.Cˣ) =
      algebraMap ℚ G.C v.2 * Q.β at hsim
  constructor
  · change v.1 * P.γ = P.γ * v.1
    apply (MulAut.conj y).injective
    simpa only [map_mul, ← hγ] using hcomm
  · change (v.1 : G.C) * P.β * sh G v.1 = algebraMap ℚ G.C v.2 * P.β
    apply drel_cancel y _ _ s hs
    rw [hβ, drel_key y v.1 P.β s, drel_scal y P.β s (v.2 : ℚ)] at hsim
    exact hsim

theorem solution (P Q : DPair G) (y : G.Cˣ) (s : ℚ) (hs : s ≠ 0)
    (hβ : (Q.β : G.C) = algebraMap ℚ G.C s * (y * P.β * sh G y))
    (hγ : Q.γ = y * P.γ * y⁻¹) : P.cent.map (cj y).toMonoidHom = Q.cent := by
  apply SetLike.ext
  intro w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact drel_mem_of P Q y s hβ hγ v hv
  · intro hw
    exact ⟨(cj y).symm w, drel_mem_back P Q y s hs hβ hγ w hw, (cj y).apply_symm_apply w⟩
