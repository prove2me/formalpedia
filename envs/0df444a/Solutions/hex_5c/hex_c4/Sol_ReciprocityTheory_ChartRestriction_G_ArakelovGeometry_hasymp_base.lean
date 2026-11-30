-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.hasymp_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:48:55.634218+00:00
-- url     : https://prove2.me/submissions/18be3b4f-a2c4-4b17-981b-875ad4d21153

import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_53.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HilbertMultidegreePieceDivisorSum
import Theorems.hex_ac.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_multigraded_length_stable_dim_zero
import Theorems.hex_70.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_dehom
import Theorems.hex_22.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_mPiece_pos
import Theorems.hex_c7.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_finite_mPiece
import Theorems.hex_a5.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_natCard_eq_pow_length
import Theorems.hex_f0.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_walk_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {p : ℕ} (hp : p.Prime) {L : ℝ} (hL : L = Real.log p) {W : Ideal (MRing ι)}
    (hW : IsMultiProjPrime W) (hpW : (p : MRing ι) ∈ W)
    (hd : ringKrullDim (MRing ι ⧸ W) = ((0 + Fintype.card K : ℕ) : WithBot ℕ∞)) : HAsymp L 0 W := by
  have hW0 := hW
  obtain ⟨hWp, hWm, hWr⟩ := hW0
  have hp0 : 0 < p := hp.pos
  choose a₀ ha₀ using fun b : K => multigraded_length_stable_dim_zero hp hW hpW hd b
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℕ, ∀ b, a₀ b ≤ a₁ :=
    ⟨Finset.univ.sup a₀, fun b => Finset.le_sup (Finset.mem_univ b)⟩

  have hconst_lg : ∀ a : K → ℕ, (∀ k, a₁ ≤ a k) → lg W a = lg W (fun _ => a₁) := by
    have hwalk := walk_bound (fun a => lg W a - lg W (fun _ => a₁)) a₁ 0 (le_refl (0 : ℝ))
      (by
        intro a b ha _
        have h1 := ha₀ b a (fun k => (ha₁ b).trans (ha k))
        simp [h1])
    intro a ha
    have h1 := hwalk a ha
    simp only [sub_self, abs_zero, zero_add, Nat.cast_zero, mul_zero, zero_mul] at h1
    have h2 : |lg W a - lg W (fun _ => a₁)| = 0 := le_antisymm h1 (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h2
    exact h2
  have hcard : ∀ a : K → ℕ, (∀ k, a₁ ≤ a k) →
      Nat.card (mPiece W a) = Nat.card (mPiece W (fun _ => a₁)) := by
    intro a ha
    have h := hconst_lg a ha
    simp only [lg] at h
    have h1 : (0 : ℝ) < Nat.card (mPiece W a) := by
      exact_mod_cast card_mPiece_pos W a hp0 hpW
    have h2 : (0 : ℝ) < Nat.card (mPiece W (fun _ => a₁)) := by
      exact_mod_cast card_mPiece_pos W _ hp0 hpW
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) h
  let i : ∀ k, ι k := fun k => (hWr k).choose
  have hi : ∀ k, (X ⟨k, i k⟩ : MRing ι) ∉ W := fun k => (hWr k).choose_spec
  have hD : Nat.card (MRing ι ⧸ dehomI W i) = Nat.card (mPiece W (fun _ => a₁)) :=
    card_dehom hWp hWm hi hcard (fun a => finite_mPiece W a hp0 hpW)
      (a := fun _ => a₁) (fun _ => le_refl _)
  have hpD : (p : MRing ι) ∈ dehomI W i := by
    rw [dehomI]
    exact Ideal.mem_sup_left hpW
  have hA : ∀ x : MRing ι ⧸ dehomI W i, p • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk (dehomI W i)) p, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right y _ hpD
  haveI : Finite (MRing ι ⧸ dehomI W i) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact (card_mPiece_pos W _ hp0 hpW).ne')
  have hpow := natCard_eq_pow_length hp hA
  refine ⟨a₁, 0, le_refl 0, fun a ha => ?_⟩
  have hgeo : geoNum 0 W (fun _ k => (a k : ℤ)) =
      ((Module.length ℤ (MRing ι ⧸ dehomI W i)).toNat : ℤ) := by
    rw [geoNum, dif_pos hWr]
    rfl
  have hc : (Nat.card (mPiece W a) : ℝ) =
      (p : ℝ) ^ (Module.length ℤ (MRing ι ⧸ dehomI W i)).toNat := by
    rw [hcard a ha, ← hD, hpow]
    norm_cast
  have h0 : lg W a - appr L 0 W a = 0 := by
    rw [lg, appr, hc, hgeo, Real.log_pow, hL]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one]
    push_cast
    ring
  rw [h0]
  simp
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
