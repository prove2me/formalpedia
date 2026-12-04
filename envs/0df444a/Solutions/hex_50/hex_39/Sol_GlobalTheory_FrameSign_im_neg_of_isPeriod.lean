-- Prove2me | solution 1 for GlobalTheory.FrameSign.im_neg_of_isPeriod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:13:41.645295+00:00
-- url     : https://prove2.me/submissions/39e0b5d9-5c9f-4a83-9191-a4ecdcf56231

import Mathlib
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RigFrame
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmTypeLetterFrameColumnDictionary
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TriangularFrameMovesPeriodBlockTriangular
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Theorems.hex_ec.hex_6d.Thm_GlobalTheory_FrameSign_im_hermForm_signed
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_FrameSign_pos_of_pullback_pos
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_FrameUnif_exists_letter_equiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_be.hex_a8.Thm_GlobalTheory_PerBor_moveMat_mulVec
import Theorems.hex_73.hex_a7.Thm_GlobalTheory_UnitDet_eq_of_im_hermForm_eq
import Theorems.hex_34.hex_d5.Thm_GlobalTheory_UnitDet_hermForm_mulVec
import Theorems.hex_59.hex_12.Thm_GlobalTheory_UnitFrames_frame_mul_triangular_orthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif GlobalTheory.FrameNorm
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.FrameSign
namespace GlobalTheory.FrameSign
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (σ : c.F →+* ℂ) (g : ℕ) (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (D : Datum H) (r : ℕ) (X : Data E r) (φ : D.La ≃ₗ[𝓞 E] X.Λ), GoodEmb c σ → r = Dw.p + Dw.q → X.p0 = Dw.q → (∀ τ : E →+* ℂ, τ ∈ X.Ψ ↔ τ (H.rt : E) = H.rt0) → (∀ a b, ((D.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b))) → ∀ x ∈ X.dom, ∀ P : D.La →+ (Fin g → ℂ), (∀ a j, P a j = perFr X x (φ a : Fin r → E) (relab c σ (e j).1) (e j).2) → IsPeriod D (fun j => relab c σ (e j).1) P → r ≠ 0 → ∀ τ ∈ X.Ψ, (τ X.ξ0).im < 0 := by
  intro E _ _ _ H Dw l c σ g e D r X φ hgood hr hp0 hΨ hEF x hx P hP hper hr0 τ hτ
  classical

  have hrtE : (H.rt : E) ^ 2 = -(H.d : E) := by
    simpa using congrArg (fun z : 𝓞 E => (z : E)) H.5
  have hrt : ∀ τ' : E →+* ℂ, relab c σ τ' (H.rt : E) = H.rt0 ↔ τ' (H.rt : E) = H.rt0 := by
    intro τ'
    have hs : (τ' (H.rt : E)) ^ 2 = H.rt0 ^ 2 := by
      rw [← map_pow, hrtE, H.12]
      simp
    have hv : relab c σ τ' (H.rt : E) = σ ⟨τ' (H.rt : E), c.conj τ' _⟩ := rfl
    have hz : σ (IntermediateField.inclusion c.le (baseKA l).ρ) = H.rt0 := hgood
    have hz0 : ((IntermediateField.inclusion c.le (baseKA l).ρ : c.F) : ℂ) = H.rt0 := rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · have he : (⟨τ' (H.rt : E), c.conj τ' _⟩ : c.F) = IntermediateField.inclusion c.le (baseKA l).ρ :=
        Subtype.ext (h.trans hz0.symm)
      rw [hv, he, hz]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · have he : (⟨τ' (H.rt : E), c.conj τ' _⟩ : c.F) = -IntermediateField.inclusion c.le (baseKA l).ρ := by
        apply Subtype.ext
        show τ' (H.rt : E) = ((-IntermediateField.inclusion c.le (baseKA l).ρ : c.F) : ℂ)
        rw [h, IntermediateField.coe_neg, hz0]
      rw [hv, he, map_neg, hz, h]
  have hρinj : Function.Injective (relab c σ) := by
    intro τ1 τ2 h12
    ext a
    have h : σ ⟨τ1 a, c.conj τ1 a⟩ = σ ⟨τ2 a, c.conj τ2 a⟩ := congrArg (fun ρ' : E →+* ℂ => ρ' a) h12
    exact congrArg Subtype.val (σ.injective h)
  have hρ : Function.Bijective (relab c σ) := Finite.injective_iff_bijective.mp hρinj
  have hmult : ∀ τ' : E →+* ℂ, Dw.mult τ' = if τ' (H.rt : E) = H.rt0 then Dw.p else Dw.q := fun _ => rfl
  obtain ⟨f, hf⟩ := GlobalTheory.FrameUnif.exists_letter_equiv X.Ψ X.cmType Dw.p Dw.q r hr (relab c σ) hρ Dw.mult
    (fun τ' h => by rw [hmult, if_pos ((hrt τ').1 ((hΨ _).1 h))])
    (fun τ' h => by rw [hmult, if_neg (fun h' => h ((hΨ _).2 ((hrt τ').2 h')))])
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin g ≃ X.Ψ × Fin r, ∀ k,
      (relab c σ (e k).1 ∈ X.Ψ ∧ (idx k).1.1 = relab c σ (e k).1 ∧ ((idx k).2 : ℕ) = Dw.q + (e k).2) ∨
      (relab c σ (e k).1 ∉ X.Ψ ∧ (idx k).1.1 = ComplexEmbedding.conjugate (relab c σ (e k).1) ∧
        ((idx k).2 : ℕ) = Dw.q - 1 - (e k).2 ∧ ((e k).2 : ℕ) < Dw.q) :=
    ⟨e.trans f, fun k => hf (e k)⟩

  have hPa : ∀ a k, P a k = if ((idx k).2 : ℕ) < Dw.q then
      hermC (idx k).1.1 X.Gm (col (mat x (idx k).1) (idx k).2) (Data.emb (idx k).1.1 (φ a : Fin r → E))
      else ((mat x (idx k).1)⁻¹ *ᵥ Data.emb (idx k).1.1 (φ a : Fin r → E)) (idx k).2 := by
    intro a k
    rw [hP a k]
    unfold perFr
    rcases hidx k with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · have hi : X.p0 + ((e k).2 : ℕ) < r := by rw [hp0, ← h3]; exact (idx k).2.isLt
      have hk1 : (idx k).1 = ⟨relab c σ (e k).1, h1⟩ := Subtype.ext h2
      have hk2 : (idx k).2 = ⟨X.p0 + (e k).2, hi⟩ :=
        Fin.ext (show ((idx k).2 : ℕ) = X.p0 + (e k).2 by rw [hp0]; exact h3)
      have hnot : ¬ (((idx k).2 : ℕ) < Dw.q) := by rw [h3]; omega
      rw [dif_pos h1, dif_pos hi, if_neg hnot, hk1, hk2]
    · have hc : conjEmb (relab c σ (e k).1) ∈ X.Ψ := by
        have h5 := (idx k).1.2
        rw [h2] at h5
        exact h5
      have hj : X.p0 - 1 - ((e k).2 : ℕ) < r := by rw [hp0, ← h3]; exact (idx k).2.isLt
      have hk1 : (idx k).1 = ⟨conjEmb (relab c σ (e k).1), hc⟩ := Subtype.ext h2
      have hk2 : (idx k).2 = ⟨X.p0 - 1 - (e k).2, hj⟩ :=
        Fin.ext (show ((idx k).2 : ℕ) = X.p0 - 1 - (e k).2 by rw [hp0]; exact h3)
      have hlt : ((idx k).2 : ℕ) < Dw.q := by rw [h3]; omega
      rw [dif_neg h1, dif_pos hc, dif_pos hj, if_pos hlt, hk1, hk2]

  obtain ⟨x₀, b, hb, hon, rfl⟩ :=
    (GlobalTheory.UnitFrames.frame_mul_triangular_orthonormal E r X.p0 X.Ψ X.Gm X.Gm_herm).1 x hx
  rw [hp0] at hon
  have hξ' : cc (-X.ξ0) = -(-X.ξ0) := by
    have h := X.ξ0_im
    unfold cc at h ⊢
    rw [map_neg, h]
  let Q : (Fin r → E) → Fin g → ℂ := fun v k => if ((idx k).2 : ℕ) < Dw.q then
      hermC (idx k).1.1 X.Gm (col (mat (rmul x b) (idx k).1) (idx k).2) (Data.emb (idx k).1.1 v)
      else ((mat (rmul x b) (idx k).1)⁻¹ *ᵥ Data.emb (idx k).1.1 v) (idx k).2
  have hform : ∀ a a', (hermForm (Matrix.diagonal fun k => ((2 * ((idx k).1.1 (-X.ξ0)).im : ℝ) : ℂ))
      (Q (φ a)) (Q (φ a'))).im = ((D.EF a a' : ℤ) : ℝ) := by
    intro a a'
    rw [im_hermForm_signed Dw.q (-X.ξ0) X.Gm X.Ψ X.cmType idx hξ' (rmul x b) hon Q (fun v k => rfl),
      ← hEF a a', Rat.cast_intCast]
  have hmove : ∀ a, Q (φ a) = GlobalTheory.PerBor.moveMat Dw.q idx b *ᵥ P a := fun a =>
    GlobalTheory.PerBor.moveMat_mulVec Dw.q idx hb X.Gm x (φ a : Fin r → E) (P a) (Q (φ a)) (hPa a) (fun k => rfl)
  obtain ⟨-, -, -, hspan, Hm, -, hpos, hIm⟩ := hper

  have hHm : Hm = (GlobalTheory.PerBor.moveMat Dw.q idx b)ᵀ *
      ((Matrix.diagonal fun k => ((2 * ((idx k).1.1 (-X.ξ0)).im : ℝ) : ℂ)) *
        (GlobalTheory.PerBor.moveMat Dw.q idx b).map (starRingEnd ℂ)) := by
    apply GlobalTheory.UnitDet.eq_of_im_hermForm_eq (Set.range P) hspan
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    rw [hIm, ← GlobalTheory.UnitDet.hermForm_mulVec, ← hmove, ← hmove, hform]
  have hpos' : ∀ z : Fin g → ℂ, z ≠ 0 →
      0 < (hermForm (Matrix.diagonal fun k => ((2 * ((idx k).1.1 (-X.ξ0)).im : ℝ) : ℂ))
        (GlobalTheory.PerBor.moveMat Dw.q idx b *ᵥ z) (GlobalTheory.PerBor.moveMat Dw.q idx b *ᵥ z)).re := by
    intro z hz
    rw [GlobalTheory.UnitDet.hermForm_mulVec, ← hHm]
    exact hpos z hz
  have hr0' : 0 < r := Nat.pos_of_ne_zero hr0
  have h1 : (idx (idx.symm (⟨τ, hτ⟩, ⟨0, hr0'⟩))).1.1 = τ := by rw [Equiv.apply_symm_apply]
  have key : 0 < 2 * ((idx (idx.symm (⟨τ, hτ⟩, ⟨0, hr0'⟩))).1.1 (-X.ξ0)).im :=
    pos_of_pullback_pos (fun k => 2 * ((idx k).1.1 (-X.ξ0)).im) (GlobalTheory.PerBor.moveMat Dw.q idx b) hpos' _
  rw [h1, map_neg, Complex.neg_im] at key
  linarith
end GlobalTheory.FrameSign
