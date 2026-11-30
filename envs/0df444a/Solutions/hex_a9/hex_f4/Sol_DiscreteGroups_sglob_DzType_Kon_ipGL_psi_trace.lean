-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.ipGL_psi_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:39:13.639614+00:00
-- url     : https://prove2.me/submissions/9c5c6e11-d020-469c-aa82-51f845b2f9dc

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Theorems.hex_24.hex_0d.Thm_DiscreteGroups_sglob_DzType_Kon_sum_filter_aC
import Theorems.hex_65.hex_63.Thm_DiscreteGroups_sglob_DzType_Kon_mass_eq_zero_of_not_primary
import Theorems.hex_d4.hex_30.Thm_DiscreteGroups_sglob_DzType_Kon_mem_polys
import Theorems.hex_a3.hex_05.Thm_DiscreteGroups_sglob_DzType_Kon_finsum_mass_eq
import Theorems.hex_36.hex_3b.Thm_DiscreteGroups_sglob_DzType_Kon_expand_primary
import Theorems.hex_bf.hex_b0.Thm_GlobalTheory_CuspGL_ipGL_charpoly_eq_finsum_mass
import Theorems.hex_40.hex_c0.Thm_GlobalTheory_T_invertibleEndInnerProduct_rootPowerSum_mobius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 0 < Module.finrank F V) (θ : AlgebraicClosure F →* ℂ)
    (hθ : ∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) (k : ℕ) (ψ : F → ℂ) :
    ipGL (psi (rootSum θ k) V) (fun x => ψ (-(LinearMap.charpoly x).nextCoeff)) =
      glCard F (Module.finrank F V) * star (aC (Module.finrank F V) θ (hT (Module.finrank F V) ψ) k) := by
  classical
  have hl : ∀ l, ∑ P ∈ polys (F := F) V, mass (psi (rootSum θ k) V) P * star (rootSum θ l P) =
      glCard F (Module.finrank F V) * (((Finset.range (Module.finrank F V)).filter fun i =>
        k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ Module.finrank F V - 1]).card : ℂ) := by
    intro l
    rw [← finsum_mass_eq, ← ipGL_charpoly_eq_finsum_mass F V _ (rootSum θ l)]
    exact GlobalTheory.T.invertibleEndInnerProduct_rootPowerSum_mobius F V θ hθ hn k l
  rw [ipGL_charpoly_eq_finsum_mass F V _ (fun P => ψ (-P.nextCoeff)), finsum_mass_eq]
  set n := Module.finrank F V with hndef
  set φ := psi (rootSum θ k) V with hφ
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have key : ∀ P ∈ polys (F := F) V,
      mass φ P * star (ψ (-P.nextCoeff)) = (n : ℂ)⁻¹ * ∑ l ∈ Finset.range (Nat.card F ^ n - 1),
        star (aC n θ (hT n ψ) l) * (mass φ P * star (rootSum θ l P)) := by
    intro P hP
    obtain ⟨hPm, hPd, hP0⟩ := (mem_polys.1 hP).2
    by_cases hpr : ∃ (f : F[X]) (m : ℕ), f.Monic ∧ Irreducible f ∧ 0 < m ∧ P = f ^ m
    · obtain ⟨f, m, hf, hirr, hm, hPf⟩ := hpr
      have e := expand_primary hn θ hθ ψ P f m hf hirr hm hPf hPd hP0
      have e' : ψ (-P.nextCoeff) = (n : ℂ)⁻¹ *
          ∑ l ∈ Finset.range (Nat.card F ^ n - 1), aC n θ (hT n ψ) l * rootSum θ l P := by
        rw [← e]; field_simp
      rw [e', star_mul', star_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul', star_inv₀, star_natCast]; ring
    · rw [mass_eq_zero_of_not_primary V hn θ k P hpr]; simp
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [hl]
  have e2 : ∀ l ∈ Finset.range (Nat.card F ^ n - 1), star (aC n θ (hT n ψ) l) * (glCard F n *
      (((Finset.range n).filter fun i => k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1]).card : ℂ)) =
      glCard F n * (star (aC n θ (hT n ψ) l) *
      (((Finset.range n).filter fun i => k * Nat.card F ^ i ≡ l [MOD Nat.card F ^ n - 1]).card : ℂ)) :=
    fun l _ => by ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, sum_filter_aC hn θ ψ k]
  field_simp
end DiscreteGroups.sglob.DzType.Kon
