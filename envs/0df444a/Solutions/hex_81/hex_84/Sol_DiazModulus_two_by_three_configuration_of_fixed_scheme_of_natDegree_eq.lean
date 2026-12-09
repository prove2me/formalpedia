-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_fixed_scheme_of_natDegree_eq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:31.585699+00:00
-- url     : https://prove2.me/submissions/56c3481d-4b37-49cb-bcbe-f9549b437fae

import Mathlib
import Theorems.hex_6e.hex_78.Thm_DiazModulus_exists_mem_isCoprime_of_forall_exists_eval_ne_zero
import Theorems.hex_2a.hex_56.Thm_DiazModulus_finrank_ratio_mod_add_finrank_mul_mem_eq
import Theorems.hex_64.hex_ce.Thm_DiazModulus_finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq
import Theorems.hex_c0.hex_9d.Thm_DiazModulus_exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree
import Theorems.hex_42.hex_21.Thm_DiazModulus_two_mul_finrank_isotropic_le_of_trace_form_nondegenerate
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree
import Theorems.hex_2d.hex_2a.Thm_DiazModulus_exists_subalgebra_of_one_mem_of_mul_le
import Theorems.hex_98.hex_d9.Thm_DiazModulus_two_by_three_configuration_of_le_subalgebra_mul
import Theorems.hex_9d.hex_fd.Thm_DiazModulus_two_by_three_configuration_of_mul_degreeLT_four_le
import Theorems.hex_53.hex_f0.Thm_DiazModulus_exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ
import Theorems.hex_f7.hex_95.Thm_DiazModulus_exists_quadratic_divisor_pencil_of_finrank_eq_six
import Theorems.hex_02.hex_c5.Thm_DiazModulus_two_by_three_configuration_of_degree_le_eight_of_pencil

open Polynomial

namespace DiazModulus

theorem two_by_three_configuration_of_fixed_scheme_of_natDegree_eq_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq, Module.finrank_fin_fun]

/-- Steps 3–7 after normalisation (`deg w = ρ`, no root at infinity). -/
theorem two_by_three_configuration_of_fixed_scheme_of_natDegree_eq {k : Type*} [Field k] [IsAlgClosed k] (n m : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m))
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) (w : k[X]) (ρ : ℕ)
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (hdeg : w.natDegree = ρ) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  classical
  obtain ⟨hw, -, hρm, hwF, ψ, hψ, hk⟩ := hQ
  haveI : FiniteDimensional k (AdjoinRoot w) := (AdjoinRoot.powerBasis hw).finite
  have hA : Module.finrank k (AdjoinRoot w) = ρ := (finrank_adjoinRoot_eq_natDegree w hw).trans hdeg
  -- Step 3: `f₀`, `S`, `K_w`
  obtain ⟨f₀, hf₀F, hf₀⟩ := exists_mem_isCoprime_of_forall_exists_eval_ne_zero F hb.1 w hw
  obtain ⟨a, b, hab⟩ := hf₀
  set v : AdjoinRoot w := AdjoinRoot.mk w a with hv
  have hvu : v * AdjoinRoot.mk w f₀ = 1 := by
    have h := congrArg (AdjoinRoot.mk w) hab
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
    exact h
  set S : Submodule k (AdjoinRoot w) :=
    (F.map (AdjoinRoot.mkₐ w).toLinearMap).map (LinearMap.mulLeft k v) with hSdef
  have hmk : ∀ f : k[X], AdjoinRoot.mkₐ w f = AdjoinRoot.mk w f := fun f => rfl
  have hkey : ∀ f : k[X], AdjoinRoot.mk w f = v * AdjoinRoot.mk w f * AdjoinRoot.mk w f₀ := by
    intro f
    rw [mul_comm v, mul_assoc, hvu, mul_one]
  have hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀ := by
    intro s
    simp only [hSdef, Submodule.mem_map, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, hmk]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, hkey f⟩
    · rintro ⟨f, hf, hfs⟩
      refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
      rw [hfs, mul_comm s, ← mul_assoc, hvu, one_mul]
  set Kw : Submodule k k[X] := degreeLT k (m + 1 - ρ) ⊓ F.comap (LinearMap.mulLeft k w) with hKwdef
  have hKw : ∀ z : k[X], z ∈ Kw ↔ z ∈ degreeLT k (m + 1 - ρ) ∧ w * z ∈ F := by
    intro z; simp [hKwdef]
  have hf₀c : IsCoprime f₀ w := ⟨a, b, hab⟩
  have h1 : (1 : AdjoinRoot w) ∈ S := (hS 1).2 ⟨f₀, hf₀F, by rw [one_mul]⟩
  have hSS : S ≤ S * S := fun s hs => by
    simpa using Submodule.mul_mem_mul hs h1
  -- dimension counts
  have hSK := finrank_ratio_mod_add_finrank_mul_mem_eq m ρ F hF w f₀ hw hdeg hf₀c S hS Kw hKw
  have hS2 := finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq m ρ F hF w f₀ hw hdeg (by omega) hf₀c hwF S hS
  obtain ⟨ψ₀, hψ₀S, hψ₀⟩ := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree m ρ F hF w f₀ hw hdeg (by omega) hf₀c hwF ψ hψ hk S hS
  have hiso := two_mul_finrank_isotropic_le_of_trace_form_nondegenerate ψ₀ hψ₀ S hψ₀S
  rw [hA] at hiso
  have hKle : Module.finrank k Kw ≤ m + 1 - ρ := by
    have := Submodule.finrank_mono (show Kw ≤ degreeLT k (m + 1 - ρ) from inf_le_left)
    rwa [two_by_three_configuration_of_fixed_scheme_of_natDegree_eq_aux_finrank_degreeLT] at this
  have hSle : Module.finrank k S ≤ Module.finrank k ↥(S * S) := Submodule.finrank_mono hSS
  have hFB : ∀ T : Submodule k (AdjoinRoot w), S ≤ T →
      ∀ f ∈ F, ∃ t ∈ T, AdjoinRoot.mk w f = t * AdjoinRoot.mk w f₀ := by
    intro T hT f hf
    exact ⟨v * AdjoinRoot.mk w f, hT ((hS _).2 ⟨f, hf, hkey f⟩), hkey f⟩
  have hF' : F ≤ degreeLT k (2 * n - 3) := by
    have : m + 1 = 2 * n - 3 := by omega
    rw [← this]; exact hF
  have hρ' : w.natDegree ≤ 2 * n - 3 := by omega
  by_cases hSeq : S * S = S
  · -- Step 4
    obtain ⟨B, hB⟩ := exists_subalgebra_of_one_mem_of_mul_le S h1 hSeq.le
    have hBr : Module.finrank k B = Module.finrank k S := by
      rw [← Subalgebra.finrank_toSubmodule, hB]
    rw [hSeq] at hS2
    exact two_by_three_configuration_of_le_subalgebra_mul n hn w f₀ hw hρ' hf₀c B (ρ - Module.finrank k S)
      (by rw [hA, hBr]; omega) (by omega) F hF' hdim (hFB _ hB.ge)
  -- Step 5
  have hlt : Module.finrank k S < Module.finrank k ↥(S * S) := by
    rcases hSle.lt_or_eq with h | h
    · exact h
    · exact absurd (Submodule.eq_of_le_of_finrank_eq hSS h).symm hSeq
  have hdS : Module.finrank k S + (n - 3) = ρ := by omega
  have hdS2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1 := by omega
  have hKfull : Kw = degreeLT k (m + 1 - ρ) :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left
      (by rw [two_by_three_configuration_of_fixed_scheme_of_natDegree_eq_aux_finrank_degreeLT]; omega)
  have hwP : ∀ z ∈ degreeLT k (m + 1 - ρ), w * z ∈ F := by
    intro z hz
    rw [← hKfull] at hz
    exact ((hKw z).1 hz).2
  by_cases hρc : ρ ≤ 2 * n - 7
  · exact two_by_three_configuration_of_mul_degreeLT_four_le F w hw fun z hz =>
      hwP z (degreeLT_mono (by omega) hz)
  have hρeq : ρ = 2 * n - 6 := by omega
  by_cases h3 : S * S * S = S * S
  · -- `B = S²`
    have hT : S * S * (S * S) ≤ S * S := by
      rw [← mul_assoc, h3, h3]
    obtain ⟨B, hB⟩ := exists_subalgebra_of_one_mem_of_mul_le (S * S) (hSS h1) hT
    have hBr : Module.finrank k B = Module.finrank k ↥(S * S) := by
      rw [← Subalgebra.finrank_toSubmodule, hB]
    exact two_by_three_configuration_of_le_subalgebra_mul n hn w f₀ hw hρ' hf₀c B (n - 4)
      (by rw [hA, hBr]; omega) (by omega) F hF' hdim (hFB _ (hB ▸ hSS))
  -- Step 6
  obtain ⟨B, hSB, hBcodim, -⟩ := exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ (n - 3) ψ₀ hψ₀ S h1 hψ₀S (by omega) (by omega)
    (by omega) h3
  by_cases hn7 : 7 ≤ n
  · exact two_by_three_configuration_of_le_subalgebra_mul n hn w f₀ hw hρ' hf₀c B (n - 3 - 2) hBcodim (by omega) F hF' hdim
      (hFB _ hSB)
  -- Step 7
  have hn6 : n = 6 := by omega
  subst hn6
  obtain ⟨π₀, g, -, hπ₀, hg, hind, hker⟩ :=
    exists_quadratic_divisor_pencil_of_finrank_eq_six w (by omega) ψ₀ hψ₀ S h1 hψ₀S (by omega) (by omega) h3
  exact two_by_three_configuration_of_degree_le_eight_of_pencil F (by simpa [hm] using hF) hdim w f₀ (by omega) hf₀c
    (fun z hz => hwP z (by simpa [hm, hρeq] using hz)) S hS π₀ g hπ₀.le hg hind hker

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] [IsAlgClosed k] (n m : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m))
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) (w : k[X]) (ρ : ℕ)
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (hdeg : w.natDegree = ρ) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_fixed_scheme_of_natDegree_eq n m hn hm F hF hdim hb hsq w ρ hQ hdeg
