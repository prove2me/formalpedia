-- Prove2me | solution 1 for GlobalTheory.AnArc.eq_mul_thetaCharOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:51.254804+00:00
-- url     : https://prove2.me/submissions/a5c58215-4436-45cd-b6d8-07633d13de8a

import Mathlib
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_b4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SmulPeriodMapMkZeroFstEqNegForm
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Definitions.hex_0e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TwoDvdMultiplierOfThetaZActEqUnitMul
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Theorems.hex_dc.hex_7c.Thm_GlobalTheory_AnArc_dot_coord_torus
import Theorems.hex_b3.hex_a8.Thm_GlobalTheory_AnArc_coord_torus_eq_zero
import Theorems.hex_e1.hex_80.Thm_GlobalTheory_AnArc_norm_e
import Theorems.hex_fd.hex_6c.Thm_GlobalTheory_CanTh_hasSum_thTerm
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_b0.hex_e8.Thm_GlobalTheory_CanTh_thTerm_add_var
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi thetaChar thetaCharOff omegaStd)
open ReciprocityTheory.PTheta Matrix
open GlobalTheory.AnArc
open ThetaCompare
variable {O : Type} [CommRing O] [StarRing O] {A : AnArc O}
variable {g : ℕ} {Φ : A.V ≃ₗ[ℂ] (Fin g → ℂ)} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] A.La} {S : Finset (Fin g)}
  {τ : ℂ → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.AnArc
theorem _root_.solution (hEF : ∀ u v, A.EF (bas u) (bas v) = -omegaStd u v)
    (hS : ∀ u, (bas u).y = 0 ↔ ∀ k ∈ S, u (.inr k) = 0)
    (hΦ : ∀ w u, Φ (A.Pw w (bas u)) = τ w *ᵥ ofIntVec (fun k => u (.inr k)) + ofIntVec (fun k => u (.inl k)))
    {th : (Fin A.gB → ℂ) → ℂ} {w : ℂ} {v : A.V}
    (hsum : Summable fun μ => A.term 1 0 th μ v * eTwoPi (w * A.exponent 1 0 μ))
    (hτ : τ w ∈ SiegelH (Fin g)) {a b : Fin g → ℝ} (ha : ∀ k ∈ S, a k = 0) {c : ℂ}
    (h : ∀ l, A.Sum 1 0 th w (v + (l, 0)) =
      c * thetaChar (τ w) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ (v + (l, 0)))) :
    th v.2 = c * thetaCharOff S (τ w) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (Φ v) := by
  let p : (Fin g → ℤ) → A.X := fun n => (bas (Sum.elim 0 n)).y
  let G : A.X → ℂ := fun μ => ∑' n : p ⁻¹' {μ}, c * CanTh.thTerm (τ w) a b (Φ v) n
  have hG : ∀ l : A.X →+ ℂ, HasSum (fun μ => G μ * eTwoPi (l μ)) (A.Sum 1 0 th w (v + (l, 0))) := fun l => by
    have h1 := ((CanTh.hasSum_thTerm (CanTh.mem_thetaDomain hτ.2) a b (Φ (v + (l, 0)))).mul_left c).tsum_fiberwise p
    rw [← h] at h1
    refine (funext fun μ => ?_ : (fun μ => G μ * eTwoPi (l μ)) = _) ▸ h1
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have h2 : ofIntVec n.1 ⬝ᵥ Φ (l, 0) = l (p n.1) := dot_coord_torus hEF hS hΦ (Sum.elim 0 n.1) l
    have h3 : (fun i => (a i : ℂ)) ⬝ᵥ Φ (l, 0) = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hk : k ∈ S
      · simp [ha k hk]
      · simp [coord_torus_eq_zero hEF hS hΦ l hk]
    rw [show p n.1 = μ from n.2] at h2
    rw [map_add, CanTh.thTerm_add_var, add_dotProduct, h3, add_zero, ← h2, e_def]
    change _ = c * (Complex.exp (_ * (ofIntVec n.1 ⬝ᵥ _)) * _)
    ring
  have hF : ∀ (l : A.X →+ ℂ) μ, A.term 1 0 th μ (v + (l, 0)) * eTwoPi (w * A.exponent 1 0 μ) =
      A.term 1 0 th μ v * eTwoPi (w * A.exponent 1 0 μ) * eTwoPi (l μ) := fun l μ => by
    simp [term, e_add]; ring
  have hGs : Summable G := by simpa using (hG 0).summable
  have hz := A.eq_zero_of_tsum_char (hsum.sub hGs) fun l hl => by
    have hs1 : Summable fun μ => A.term 1 0 th μ v * eTwoPi (w * A.exponent 1 0 μ) * eTwoPi (l μ) := by
      refine Summable.of_norm ?_
      simpa [norm_e, hl] using hsum.norm
    simp only [sub_mul]
    rw [hs1.tsum_sub (hG l).summable, (hG l).tsum_eq, Sum]
    simp only [hF, sub_self]
  have h0 := congrFun hz 0
  simp only [term, psi_zero, Units.val_one, one_pow, map_zero, e_zero, smul_zero, add_zero, one_mul, exponent_zero,
    Int.cast_zero, mul_zero, mul_one, Pi.zero_apply, sub_eq_zero] at h0
  rw [h0, thetaCharOff, ← tsum_mul_left]
  exact (Equiv.subtypeEquivRight (p := fun n => n ∈ p ⁻¹' {0}) (q := fun n => ∀ k ∈ S, n k = 0)
    fun n => hS (Sum.elim 0 n)).symm.tsum_eq _ |>.symm
end GlobalTheory.AnArc
