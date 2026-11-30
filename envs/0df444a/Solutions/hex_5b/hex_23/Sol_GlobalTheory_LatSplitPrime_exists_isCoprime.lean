-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_isCoprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:57.811781+00:00
-- url     : https://prove2.me/submissions/939fa7b2-77ce-4c33-a4b3-19c6fd6ebb4e

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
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
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [IsDedekindDomain O] [AddCommGroup M] [Module O M] (σ : O →+* O) (h : M →ₗ[O] M →ₛₗ[σ] O) (q : O) (W : Submodule O M), q ≠ 0 → (∀ a, σ (σ a) = a) → (∀ x, σ (h x x) = h x x) → (∀ P : Ideal O, P.IsMaximal → q ∈ P → ∃ f ∈ W, h f f ∉ P) → ∃ f ∈ W, IsCoprime (h f f) q := by
  intro O M _ _ _ _ σ h q W hq hσ hs hloc
  classical
  have key : ∀ S : Finset (Ideal O), (∀ P ∈ S, P.IsMaximal ∧ q ∈ P) → ∃ f ∈ W, ∀ P ∈ S, h f f ∉ P := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨0, W.zero_mem, by simp⟩
    | insert P₀ S _ ih =>
      intro hS
      obtain ⟨f, hf, hfS⟩ := ih fun P hP => hS P (Finset.mem_insert_of_mem hP)
      obtain ⟨hP₀, hq₀⟩ := hS P₀ (Finset.mem_insert_self _ _)
      by_cases hc : h f f ∈ P₀
      swap
      · exact ⟨f, hf, fun P hP => (Finset.mem_insert.1 hP).elim (fun e => e ▸ hc) (hfS P)⟩
      obtain ⟨g, hg, hg₀⟩ := hloc P₀ hP₀ hq₀
      obtain ⟨a, ha⟩ : ∃ a, ∀ P ∈ S, 1 - a * h f f ∈ P := by
        have h1 : IsCoprime (Ideal.span {h f f}) (∏ P ∈ S, P) := IsCoprime.prod_right fun P hP => by
          obtain ⟨b, c, hc, hbc⟩ := (hS P (Finset.mem_insert_of_mem hP)).1.exists_inv (hfS P hP)
          exact Ideal.isCoprime_iff_exists.2 ⟨_, Ideal.mem_span_singleton'.2 ⟨b, rfl⟩, c, hc, hbc⟩
        obtain ⟨i, hi, j, hj, e⟩ := Ideal.isCoprime_iff_exists.1 h1
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hi
        refine ⟨a, fun P hP => ?_⟩
        rw [← e, add_sub_cancel_left]
        exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hP) hj
      set c := h f f with hcdef
      have hσc : σ c = c := hs f
      set b := (1 - a * c) * (1 - σ a * c) with hb
      have hσb : σ b = b := by
        rw [hb]
        simp only [map_mul, map_sub, map_one, hσ, hσc]
        ring
      have e : h (c • f + b • g) (c • f + b • g) = c * c * c + b * (c * (h f g + h g f)) + b * b * h g g := by
        simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hσc, hσb,
          RingHom.id_apply, ← hcdef]
        ring
      refine ⟨c • f + b • g, W.add_mem (W.smul_mem _ hf) (W.smul_mem _ hg), fun P hP hmem => ?_⟩
      rw [e] at hmem
      rcases Finset.mem_insert.1 hP with rfl | hP
      · refine hg₀ ?_
        have e2 : h g g = (c * c * c + b * (c * (h f g + h g f)) + b * b * h g g) -
            c * (c * c + b * (h f g + h g f) + (a * σ a * c - a - σ a) * (b + 1) * h g g) := by
          rw [hb]
          ring
        rw [e2]
        exact P.sub_mem hmem (P.mul_mem_right _ hc)
      · have hbP : b ∈ P := P.mul_mem_right _ (ha P hP)
        have hp := (hS P (Finset.mem_insert_of_mem hP)).1.isPrime
        have h3 : c * c * c ∈ P := by
          have := P.sub_mem hmem (P.mul_mem_right (c * (h f g + h g f) + b * h g g) hbP)
          convert this using 1
          ring
        exact hfS P hP ((hp.mem_or_mem h3).elim (fun h4 => (hp.mem_or_mem h4).elim id id) id)
  have hfin : {P : Ideal O | P ∣ Ideal.span {q}}.Finite := by
    haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd (Ideal.span {q})
      (by simpa [Ideal.span_singleton_eq_bot] using hq)
    exact Set.finite_coe_iff.1 (inferInstanceAs (Finite {P : Ideal O // P ∣ Ideal.span {q}}))
  obtain ⟨f, hf, hfS⟩ := key (hfin.toFinset.filter Ideal.IsMaximal) fun P hP => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hP
    exact ⟨hP.2, Ideal.dvd_span_singleton.1 hP.1⟩
  refine ⟨f, hf, ?_⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  refine hfS P ?_ (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨Ideal.dvd_iff_le.2 (le_sup_right.trans hle), hP⟩
end GlobalTheory.LatSplitPrime
