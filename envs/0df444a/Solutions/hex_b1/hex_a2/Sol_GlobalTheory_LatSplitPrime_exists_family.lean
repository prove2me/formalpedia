-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:47.911123+00:00
-- url     : https://prove2.me/submissions/e0451988-3690-4a0b-a58f-1edee47a18ea

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_4a.hex_a6.Thm_GlobalTheory_LatSplitPrime_exists_pos
import Theorems.hex_bc.hex_f3.Thm_GlobalTheory_LatSplitPrime_exists_notMem
import Theorems.hex_5b.hex_23.Thm_GlobalTheory_LatSplitPrime_exists_isCoprime
import Theorems.hex_64.hex_19.Thm_GlobalTheory_LatSplitPrime_exists_proj
import Theorems.hex_18.hex_33.Thm_GlobalTheory_LatSplitPrime_exists_nat_mul
import Theorems.hex_e6.hex_e4.Thm_GlobalTheory_LatSplitPrime_eventually_pos
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_OneSpace_emb_cc
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  {σ : 𝓞 E →+* 𝓞 E} {r : ℕ}
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution (h : M →ₗ[𝓞 E] M →ₛₗ[σ] 𝓞 E) (G : Matrix (Fin r) (Fin r) E)
    (φ : M →ₗ[𝓞 E] (Fin r → E)) (hinj : Function.Injective φ) (hspan : Submodule.span E (Set.range φ) = ⊤)
    (hh : ∀ x y, (h x y : E) = FD.herm G (φ x) (φ y)) (hσ : ∀ a, σ (σ a) = a) (hs : ∀ x y, σ (h x y) = h y x)
    {q : ℕ} (hq : q.Prime) (ρ : 𝓞 E) (hρ : σ ρ = -ρ) (hρq : IsCoprime (2 * ρ) (q : 𝓞 E))
    (hperf : ∀ x, (∀ y, (q : 𝓞 E) ∣ h x y) → ∃ z, x = (q : 𝓞 E) • z) {p : ℕ} (hp : p ≤ r)
    (hsig : ∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
      FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) (k : ℕ) (hk : k ≤ p) :
    ∃ v : Fin k → M, (∀ i j, i ≠ j → h (v i) (v j) = 0) ∧ (∀ i (τ : E →+* ℂ), 0 < (τ (h (v i) (v i) : E)).re) ∧
      ∀ i, IsCoprime (h (v i) (v i)) (q : 𝓞 E) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
  obtain ⟨v, ho, hpos, hc⟩ := ih (by omega)
  obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨N, m, hN, hm⟩ := exists_nat_mul hq (fun i => h (v i) (v i))
    (fun i h0 => by have := hpos i τ₀; rw [h0] at this; simp at this) hc
  have hN0 : N ≠ 0 := by rintro rfl; exact hN (dvd_zero q)
  have hNE : (N : E) ≠ 0 := by exact_mod_cast hN0
  obtain ⟨π, e, π1, π2, π3⟩ := exists_proj h v m N (map_natCast σ N) ho hm
  obtain ⟨x, hx⟩ := exists_pos E r p k G (by omega) hp hsig (fun i => φ (v i)) fun i => (m i : E) / N
  have hv : x ∈ Submodule.span E (Set.range φ) := by rw [hspan]; trivial
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (𝓞 E)⁰ E _ x hv
  rw [← LinearMap.coe_range, Submodule.span_eq] at ht
  obtain ⟨y, hy⟩ := ht
  have hy' : φ y = ((t : 𝓞 E) : E) • x := hy
  have ht0 : ((t : 𝓞 E) : E) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero t.2
  have hu : ∀ τ : E →+* ℂ, 0 < (τ (h (π y) (π y) : E)).re := fun τ => by
    have e1 : h (π y) (π y) = N * (N * h y y - ∑ i, m i * (h y (v i) * h (v i) y)) := by
      rw [π3 _ (π1 y), e]
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, mul_assoc]
    have e2 : (h (π y) (π y) : E) = (N : E) ^ 2 * (((t : 𝓞 E) : E) * FD.cc ((t : 𝓞 E) : E)) *
        (FD.herm G x x - ∑ i, (m i : E) / N * (FD.herm G x (φ (v i)) * FD.herm G (φ (v i)) x)) := by
      rw [e1]
      change algebraMap (𝓞 E) E _ = _
      simp only [map_mul, map_sub, map_sum, map_natCast, hh, hy', herm_smul_left, herm_smul_right]
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
    rw [e2, map_mul, map_mul, map_mul, GlobalTheory.OneSpace.emb_cc, Complex.mul_conj, map_pow, map_natCast]
    have h1 : 0 < Complex.normSq (τ ((t : 𝓞 E) : E)) := Complex.normSq_pos.2 ((_root_.map_ne_zero τ).2 ht0)
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 * Complex.normSq (τ ((t : 𝓞 E) : E)) := by positivity
    have h3 := mul_pos h2 (hx τ)
    rw [← Complex.re_ofReal_mul] at h3
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using h3
  have hq0 : (q : 𝓞 E) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hnot : ∀ (P : Ideal (𝓞 E)) (c : 𝓞 E), P.IsMaximal → (q : 𝓞 E) ∈ P → IsCoprime c (q : 𝓞 E) → c ∉ P := by
    rintro P c hP h1 ⟨a, b, hab⟩ h2
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (hab ▸ P.add_mem (P.mul_mem_left a h2) (P.mul_mem_left b h1)))
  obtain ⟨f, hf, hfq⟩ := exists_isCoprime (𝓞 E) M σ h q (perp h v) hq0 hσ (fun x => hs x x) fun P hP hqP =>
    exists_notMem (𝓞 E) M σ h q ρ N (perp h v) π P
      (fun a z hz => by
        have h1 : (a : E) • φ z = 0 := by
          change a • φ z = 0
          rw [← map_smul, hz, map_zero]
        rcases smul_eq_zero.1 h1 with h2 | h2
        · exact Or.inl (by exact_mod_cast h2)
        · exact Or.inr (hinj (h2.trans (map_zero φ).symm)))
      hP hqP hq0 hρ (hnot P _ hP hqP hρq)
      (hnot P _ hP hqP (Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd hq).2 hN).symm))
      (fun h0 => by
        have h1 := π1 y
        have h2 := hu τ₀
        rw [h0, Submodule.mem_bot] at h1
        rw [h1] at h2
        simp at h2)
      hperf π1 π2 π3
  obtain ⟨s, hsτ⟩ := (Filter.eventually_all.2 fun τ : E →+* ℂ => eventually_pos (τ (h f f : E)).re
    (τ ((h f (π y) + h (π y) f : 𝓞 E) : E)).re _ (hu τ) hq.pos).exists
  set w : M := f + ((q * s : ℕ) : 𝓞 E) • π y with hw
  have hwW : w ∈ perp h v := add_mem hf (Submodule.smul_mem _ _ (π1 y))
  have eww : h w w = h f f + ((q * s : ℕ) : 𝓞 E) * (h f (π y) + h (π y) f) +
      ((q * s : ℕ) : 𝓞 E) ^ 2 * h (π y) (π y) := by
    rw [hw]
    simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_natCast]
    ring
  refine ⟨Fin.cons w v, fun i j hij => ?_, fun i τ => ?_, fun i => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hwW j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hs w (v i)).symm.trans (by rw [hwW i, map_zero])
      | succ j => exact ho i j fun hh => hij (by rw [hh])
  · induction i using Fin.cases with
    | zero =>
      have := hsτ τ
      have e3 : τ (algebraMap (𝓞 E) E (h w w)) = τ (algebraMap (𝓞 E) E (h f f)) +
          (((q * s : ℕ) : ℝ) : ℂ) * τ (algebraMap (𝓞 E) E (h f (π y) + h (π y) f)) +
          ((((q * s : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * τ (algebraMap (𝓞 E) E (h (π y) (π y))) := by
        rw [eww]
        simp only [map_add, map_mul, map_pow, map_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
      change 0 < (τ (algebraMap (𝓞 E) E (h w w))).re
      rw [e3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact this
    | succ i => exact hpos i τ
  · induction i using Fin.cases with
    | zero =>
      change IsCoprime (h w w) _
      have : h w w = h f f + (q : 𝓞 E) * (s * (h f (π y) + h (π y) f) + q * s ^ 2 * h (π y) (π y)) := by
        rw [eww]
        push_cast
        ring
      rw [this]
      exact hfq.add_mul_left_left _
    | succ i => exact hc i
end GlobalTheory.LatSplitPrime
