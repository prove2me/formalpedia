-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.coset_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:11.224496+00:00
-- url     : https://prove2.me/submissions/d5085813-2b0a-4994-8412-48f859f4f2e6

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution {k E : Type*} [Field k] [Field E] [ValuativeRel E] [Algebra k E] {n r : ℕ}
    (g : GL (Fin n) E) (Y : Matrix (Fin n) (Fin r) k)
    (hY : LinearIndependent k (fun s p => Y p s))
    (A : Matrix (Fin r) (Fin n) E) (B : Matrix (Fin n) (Fin r) E)
    (hA : ∀ i j, A i j ∈ intO E) (hB : ∀ i j, B i j ∈ intO E)
    (h1 : Y.map (algebraMap k E) = (g : Matrix (Fin n) (Fin n) E) * B)
    (h2 : (g : Matrix (Fin n) (Fin n) E) = Y.map (algebraMap k E) * A) :
    ∃ y : GL (Fin n) k, (incl y)⁻¹ * g ∈ unitGL (n := Fin n) E := by
  have hBA : B * A = 1 := by
    have h3 : (g : Matrix (Fin n) (Fin n) E) * (B * A) = (g : Matrix (Fin n) (Fin n) E) * 1 := by
      rw [← Matrix.mul_assoc, ← h1, ← h2, Matrix.mul_one]
    have h4 := congrArg (fun M => ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) * M) h3
    simpa [← Matrix.mul_assoc] using h4
  have hr1 : r ≤ n := by simpa using hY.fintype_card_le_finrank
  have hr2 : n ≤ r := by
    have h3 := Matrix.rank_mul_le_left B A
    rw [hBA, Matrix.rank_one] at h3
    simpa using h3.trans (Matrix.rank_le_width B)
  obtain rfl : r = n := le_antisymm hr1 hr2
  have hAB : A * B = 1 := mul_eq_one_comm.1 hBA
  have hdetY : Y.det ≠ 0 := by
    intro h0
    have h3 : Y.map (algebraMap k E) * (A * ((g⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) = 1 := by
      rw [← Matrix.mul_assoc, ← h2]; simp
    have h4 := Matrix.det_ne_zero_of_right_inverse h3
    apply h4
    have h5 := RingHom.map_det (algebraMap k E) Y
    rw [h0, map_zero] at h5
    exact h5.symm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero Y hdetY, ?_⟩
  let A' : Matrix (Fin r) (Fin r) (intO E) := fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix (Fin r) (Fin r) (intO E) := fun i j => ⟨B i j, hB i j⟩
  have hinj : ∀ P Q : Matrix (Fin r) (Fin r) (intO E),
      P.map (intO E).subtype = Q.map (intO E).subtype → P = Q := fun P Q h =>
    Matrix.map_injective Subtype.val_injective h
  have hmap : ∀ P Q : Matrix (Fin r) (Fin r) (intO E),
      (P * Q).map (intO E).subtype = P.map (intO E).subtype * Q.map (intO E).subtype :=
    fun P Q => Matrix.map_mul
  have hA' : A'.map (intO E).subtype = A := by ext i j; rfl
  have hB' : B'.map (intO E).subtype = B := by ext i j; rfl
  have hone : (1 : Matrix (Fin r) (Fin r) (intO E)).map (intO E).subtype = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have e1 : A' * B' = 1 := hinj _ _ (by rw [hmap, hA', hB', hAB, hone])
  have e2 : B' * A' = 1 := hinj _ _ (by rw [hmap, hA', hB', hBA, hone])
  refine ⟨⟨A', B', e1, e2⟩, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  apply Units.ext
  exact h2.symm
end GlobalTheory.CompanionTheory.TfLoc.Descent
