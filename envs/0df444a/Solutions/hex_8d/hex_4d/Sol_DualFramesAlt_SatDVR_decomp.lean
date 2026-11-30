-- Prove2me | solution 1 for DualFramesAlt.SatDVR.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:42:59.15528+00:00
-- url     : https://prove2.me/submissions/0f9e09f0-7a3c-4233-a62b-59ed7d031b05

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Theorems.hex_37.hex_22.Thm_DualFramesAlt_SatDVR_le_span_comap
import Theorems.hex_ad.hex_0b.Thm_DualFramesAlt_SatDVR_finrank_span_le_finrank
import Theorems.hex_a3.hex_2b.Thm_DualFramesAlt_SatDVR_exists_isCompl_of_sat
import Theorems.hex_14.hex_6a.Thm_DualFramesAlt_SatDVR_exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing
import Theorems.hex_70.hex_ca.Thm_DualFramesAlt_SatDVR_saturated_comap_coordinateMap_of_isPrincipalIdealRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
namespace DualFramesAlt.SatDVR
theorem _root_.solution {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {r m : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    (C : ι₁ → Submodule K (Fin r → K)) (hC : ∀ τ, r ≤ Module.finrank K (C τ) + m)
    (F : ι₂ → Submodule K (Fin r → K)) (hF : ∀ τ, Module.finrank K (F τ) ≤ m) :
    ∃ L'' Lrest : Submodule O (Fin r → O), IsCompl L'' Lrest ∧
      Module.finrank O Lrest ≤ (Fintype.card ι₁ + Fintype.card ι₂) * m ∧
      (∀ τ, ∀ x ∈ L'', toK O K r x ∈ C τ) ∧
      (∀ τ, F τ ≤ Submodule.span K (toK O K r '' (Lrest : Set (Fin r → O)))) := by
  classical

  set W : Submodule K (Fin r → K) := ⨅ τ, C τ with hWdef
  set V : Submodule K (Fin r → K) := ⨆ τ, F τ with hVdef
  have hW : r ≤ Module.finrank K W + Fintype.card ι₁ * m := by
    let φ : (Fin r → K) →ₗ[K] ((τ : ι₁) → (Fin r → K) ⧸ C τ) := LinearMap.pi fun τ => (C τ).mkQ
    have hker : LinearMap.ker φ = W := by
      rw [LinearMap.ker_pi]
      simp only [Submodule.ker_mkQ, hWdef]
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank K (LinearMap.range φ) ≤ Fintype.card ι₁ * m := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_pi_fintype]
      calc ∑ τ, Module.finrank K ((Fin r → K) ⧸ C τ) ≤ ∑ _τ : ι₁, m := by
            refine Finset.sum_le_sum fun τ _ => ?_
            have h3 := Submodule.finrank_quotient_add_finrank (C τ)
            rw [Module.finrank_fin_fun] at h3
            have h4 := hC τ
            omega
        _ = Fintype.card ι₁ * m := by simp
    omega

  have hV : Module.finrank K V ≤ Fintype.card ι₂ * m := by
    have key : ∀ s : Finset ι₂, Module.finrank K ↥(s.sup F) ≤ s.card * m := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
        calc Module.finrank K ↥(F a ⊔ s.sup F)
            ≤ Module.finrank K ↥(F a) + Module.finrank K ↥(s.sup F) :=
              Submodule.finrank_add_le_finrank_add_finrank _ _
          _ ≤ m + s.card * m := add_le_add (hF a) ih
          _ = (s.card + 1) * m := by ring
    have hVs : V = Finset.univ.sup F := by rw [hVdef, Finset.sup_univ_eq_iSup]
    rw [hVs]
    simpa using key Finset.univ

  obtain ⟨hsat', -⟩ := saturated_comap_coordinateMap_of_isPrincipalIdealRing (O := O) W
  have hrkL' : Module.finrank K W ≤ Module.finrank O ((W.restrictScalars O).comap (toK O K r)) :=
    (Submodule.finrank_mono (le_span_comap (O := O) W)).trans (finrank_span_le_finrank _)
  obtain ⟨L₂, hc, hrk2⟩ := exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing _ hsat'
  set L' := (W.restrictScalars O).comap (toK O K r) with hL'

  set Y : Submodule K (Fin r → K) := V ⊔ Submodule.span K (toK O K r '' (L₂ : Set _)) with hYdef
  obtain ⟨hsatS, hrkS⟩ := saturated_comap_coordinateMap_of_isPrincipalIdealRing (O := O) Y
  set S := (Y.restrictScalars O).comap (toK O K r) with hS
  let N : Submodule O L' := S.comap L'.subtype
  have hsatN : ∀ (a : O) (x : L'), a ≠ 0 → a • x ∈ N → x ∈ N :=
    fun a x ha h => hsatS a x ha h
  obtain ⟨N₂, hN⟩ := exists_isCompl_of_sat N hsatN
  refine ⟨N₂.map L'.subtype, S, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hxS
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    have hyN : y ∈ N := hxS
    have := Submodule.disjoint_def.1 hN.disjoint y hyN hy
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    rintro x -
    have hx : x ∈ L' ⊔ L₂ := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have ha' : (⟨a, ha⟩ : L') ∈ N ⊔ N₂ := hN.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨n, hn, n₂, hn₂, hnn⟩ := Submodule.mem_sup.1 ha'
    have hbS : b ∈ S := by
      rw [hS, Submodule.mem_comap, Submodule.restrictScalars_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨b, hb, rfl⟩)
    have hnS : (n : Fin r → O) ∈ S := hn
    have hsum : a + b = (n₂ : Fin r → O) + ((n : Fin r → O) + b) := by
      have h5 := congrArg Subtype.val hnn
      simp only [Submodule.coe_add] at h5
      rw [← h5]
      abel
    rw [hsum]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hn₂) (S.add_mem hnS hbS)
  · have h1 : Module.finrank K Y ≤ Module.finrank K V +
        Module.finrank K (Submodule.span K (toK O K r '' (L₂ : Set _))) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h2 := finrank_span_le_finrank (K := K) L₂
    rw [add_mul]
    generalize Fintype.card ι₁ * m = A at *
    generalize Fintype.card ι₂ * m = B at *
    omega
  · intro τ x hx
    obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
    have hy : toK O K r (y : Fin r → O) ∈ W := y.2
    exact (iInf_le C τ) hy
  · intro τ
    calc F τ ≤ V := le_iSup F τ
      _ ≤ Y := le_sup_left
      _ ≤ _ := le_span_comap (O := O) Y
end DualFramesAlt.SatDVR
