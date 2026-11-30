-- Prove2me | solution 1 for GlobalTheory.UCls.Model.isTA_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:33.815843+00:00
-- url     : https://prove2.me/submissions/9357ce24-629c-4d11-baa6-7ab7c47f19f9

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution (hG : G.det ≠ 0) {g : Matrix (Fin n) (Fin n) (RA F E)} (hg : IsUA c G g) :
    IsTA c g.det := by
  have key : gᵀ * ratM F G * g.map (sg (FiniteAdeleRing (𝓞 F) F) c) = ratM F G := by
    ext i j
    have h := hg.2 (Pi.single i 1) (Pi.single j 1)
    have h1 : hermA c G (Pi.single i (1 : RA F E)) (Pi.single j 1) = ratM F G i j := by
      unfold hermA
      rw [Finset.sum_eq_single i (by intro b _ hb; simp [hb]) (by simp),
        Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
      simp [ratM]
    have h2 : ∀ i a, (g *ᵥ Pi.single i (1 : RA F E)) a = g a i := fun i a => by
      rw [mulVec_single_one]; rfl
    rw [← h1, ← h]
    unfold hermA
    simp only [h2]
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  have hd := congrArg det key
  have hu : IsUnit (ratM F G).det := by
    have : (ratM F G).det = (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E) G.det :=
      (AlgHom.map_det (Algebra.TensorProduct.includeRight : E →ₐ[F] RA F E) G).symm
    rw [this]
    exact (isUnit_iff_ne_zero.2 hG).map _
  have hm : (g.map (sg (FiniteAdeleRing (𝓞 F) F) c)).det = sg (FiniteAdeleRing (𝓞 F) F) c g.det :=
    (AlgHom.map_det _ g).symm
  rw [det_mul, det_mul, det_transpose, hm] at hd
  unfold IsTA
  apply hu.mul_left_cancel
  rw [mul_one]
  linear_combination hd
end GlobalTheory.UCls.Model
