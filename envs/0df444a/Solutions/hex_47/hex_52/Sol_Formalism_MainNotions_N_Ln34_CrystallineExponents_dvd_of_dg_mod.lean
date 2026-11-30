-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.dvd_of_dg_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:47:14.828061+00:00
-- url     : https://prove2.me/submissions/35f1592f-c32b-443d-b59c-3bf25210207c

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_f9.hex_33.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_indep_of_span
import Theorems.hex_3f.hex_16.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_dvd_of_dg
import Theorems.hex_5d.hex_60.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_map_smulS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
section Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
end Ser
section Cnt
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
private theorem finrank_comap_subtype_eq_finrank_inf (S N : Submodule LL E) :
    finrank LL ↥(N.comap S.subtype) = finrank LL ↥(S ⊓ N) := by
  rw [← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]
private theorem finrank_map_mkQ_add_finrank_inf (S N : Submodule LL E) [FiniteDimensional LL S] :
    finrank LL ↥(S.map N.mkQ) + finrank LL ↥(S ⊓ N) = finrank LL ↥S := by
  have h := LinearMap.finrank_range_add_finrank_ker (N.mkQ ∘ₗ S.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ,
    finrank_comap_subtype_eq_finrank_inf] at h
  exact h
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
end Cnt
section Quo
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
private theorem mkQ_mem_map_mkQ_iff_mem_sup (R S : Submodule LL E) (x : E) :
    R.mkQ x ∈ S.map R.mkQ ↔ x ∈ S ⊔ R := by
  rw [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm]
end Quo
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Fil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
end Fil
end Formalism.MainNotions.N.Ln34.CrystallineExponents
end
end

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution {r : ℕ} {F : ℤ → Submodule LL E} (hFa : Antitone F) (D R : Submodule LL E)
    [FiniteDimensional LL D] (hFD : ∀ a, F a ≤ D) (hDR : D ⊓ R = ⊥) (a₀ a₁ : ℤ) (h₀ : D ≤ F a₀)
    (h₁ : F a₁ = ⊥) {e : Fin r → ℤ → E} (hLB : ∀ m, ∃ M, LB M (e m))
    (he : ∀ m k, e m k ∈ F (-k) ⊔ R)
    (hS : ∀ k : ℤ, ∀ w ∈ F (-k), ∃ c : Fin r → LL,
      (∀ j < k, ∑ m, c m • e m j ∈ F (-j + 1) ⊔ R) ∧ ∑ m, c m • e m k - w ∈ F (-k + 1) ⊔ R)
    (hr : r ≤ finrank LL ↥D) (k : ℕ) (g : Fin r → PowerSeries LL)
    (hg : ∀ j : ℤ, ∑ m, smulS (g m) (e m) j ∈ F ((k : ℤ) - j) ⊔ R) :
    ∀ m, PowerSeries.X ^ k ∣ g m := by
  have hFa' : Antitone (fun a => (F a).map R.mkQ) := fun a b h => Submodule.map_mono (hFa h)
  have hDfin : FiniteDimensional LL ↥(D.map R.mkQ) := by
    have hrg : D.map R.mkQ = LinearMap.range (R.mkQ ∘ₗ D.subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hrg]
    infer_instance
  have h₀' : D.map R.mkQ ≤ (F a₀).map R.mkQ := Submodule.map_mono h₀
  have h₁' : D.map R.mkQ ⊓ (F a₁).map R.mkQ = ⊥ := by
    rw [h₁, Submodule.map_bot, inf_bot_eq]
  have he' : ∀ m i, R.mkQ (e m i) ∈ D.map R.mkQ ⊓ (F (-i)).map R.mkQ := by
    intro m i
    have h := (mkQ_mem_map_mkQ_iff_mem_sup R (F (-i)) (e m i)).mpr (he m i)
    exact Submodule.mem_inf.mpr ⟨Submodule.map_mono (hFD _) h, h⟩
  have hπ : ∀ (c : Fin r → LL) (j : ℤ), ∑ m, c m • R.mkQ (e m j) = R.mkQ (∑ m, c m • e m j) := by
    intro c j
    rw [map_sum]
    simp only [map_smul]
  have hS' : ∀ i : ℤ, ∀ w ∈ D.map R.mkQ ⊓ (F (-i)).map R.mkQ, ∃ c : Fin r → LL,
      (∀ j < i, ∑ m, c m • R.mkQ (e m j) ∈ (F (-j + 1)).map R.mkQ) ∧
        ∑ m, c m • R.mkQ (e m i) - w ∈ (F (-i + 1)).map R.mkQ := by
    intro i w hw
    obtain ⟨w0, hw0, rfl⟩ := (Submodule.mem_inf.mp hw).2
    obtain ⟨c, hc1, hc2⟩ := hS i w0 hw0
    refine ⟨c, fun j hj => ?_, ?_⟩
    · rw [hπ]
      exact (mkQ_mem_map_mkQ_iff_mem_sup R _ _).mpr (hc1 j hj)
    · rw [hπ, ← map_sub]
      exact (mkQ_mem_map_mkQ_iff_mem_sup R _ _).mpr hc2
  have hr' : r ≤ finrank LL ↥(D.map R.mkQ) := by
    have h := finrank_map_mkQ_add_finrank_inf D R
    rw [hDR, finrank_bot] at h
    omega
  have hind : ∀ c : Fin r → LL, (∀ j, ∑ m, c m • R.mkQ (e m j) ∈ (F (-j + 1)).map R.mkQ) → c = 0 :=
    fun c hc => indep_of_span (Fil := fun a => (F a).map R.mkQ)
      (e := fun m i => R.mkQ (e m i)) hFa' (D.map R.mkQ) a₀ a₁ h₀' h₁' he' hS' hr' c hc
  have hg' : ∀ j : ℤ, ∑ m, smulS (g m) (fun i => R.mkQ (e m i)) j ∈ (F ((k : ℤ) - j)).map R.mkQ := by
    intro j
    have hsum : ∑ m, smulS (g m) (fun i => R.mkQ (e m i)) j = R.mkQ (∑ m, smulS (g m) (e m) j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨M, hM⟩ := hLB m
      exact (map_smulS R.mkQ hM (g m) j).symm
    rw [hsum]
    exact (mkQ_mem_map_mkQ_iff_mem_sup R _ _).mpr (hg j)
  exact dvd_of_dg (Fil := fun a => (F a).map R.mkQ) (e := fun m i => R.mkQ (e m i))
    hFa' (D.map R.mkQ) a₁ h₁' he' hind k g hg'
end Formalism.MainNotions.N.Ln34.CrystallineExponents
