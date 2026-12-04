-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.count_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:19:04.035461+00:00
-- url     : https://prove2.me/submissions/e94cb97d-81c8-43c6-8b24-eb6ada18221a

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Theorems.hex_26.hex_bb.Thm_PositivityTheory_Rg_Rs_count_exists_finset_exp
import Theorems.hex_5a.hex_77.Thm_PositivityTheory_Rg_Rs_count_exists_fin_bound
import Theorems.hex_b3.hex_1b.Thm_PositivityTheory_Rg_Rs_count_exists_inf_bound
import Theorems.hex_8d.hex_f8.Thm_PositivityTheory_Rg_Rs_count_exists_ncard_box_le
import Theorems.hex_82.hex_b6.Thm_PositivityTheory_Rg_Rs_count_cen_zpow_comm
import Theorems.hex_1f.hex_86.Thm_PositivityTheory_Rg_Rs_count_mem_lat
import Theorems.hex_58.hex_0d.Thm_PositivityTheory_Rg_Rs_count_prod_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs

theorem solution : An.Count := by
  intro K _ _ n r hr hrn D Q hD hQ
  classical
  set c := count.cen K n with hc
  obtain ⟨M, hM⟩ := count.exists_finset_exp (K := K) r (by omega) hQ
  set Q' : Set (AdelicGLn.AdelicGL K n) := ⋃ m ∈ M, (fun q => c ^ (-m) * q) '' Q with hQ'_def
  have hQ' : IsCompact Q' := M.isCompact_biUnion fun m _ => hQ.image (continuous_const.mul continuous_id)
  obtain ⟨𝒦, h𝒦, hfinb⟩ := count.exists_fin_bound r hD hQ'
  obtain ⟨β, hβ, hinfb⟩ := count.exists_inf_bound r hD hQ'
  obtain ⟨C, hC, hbox⟩ := count.exists_ncard_box_le K n h𝒦
  set d := Module.finrank ℚ K
  refine ⟨M.card * (C ^ (n * n) * (1 + β) ^ (d * (n * n))), fun t ht => ?_⟩
  set T : Fin n → Fin n → ℝ := fun i j => β * (if (i : ℕ) < r ∧ r ≤ (j : ℕ) then Real.exp t else 1) with hT
  obtain ⟨hfin, hcard⟩ := hbox T (fun i j => by simp only [T]; split_ifs <;> positivity)
  set B := hfin.toFinset
  set g : ℤ × GL (Fin n) K → AdelicGLn.AdelicGL K n := fun p => AdelicGLn.diagonal K n p.2 * c ^ p.1
  set S := {γ : An.lat K n | ∃ X ∈ D, ∃ Y ∈ D, ∃ q ∈ Q,
      (γ : AdelicGLn.AdelicGL K n) = unipGL X * An.aR K n r t * q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹}
  have hsub : Subtype.val '' S ⊆ (((M ×ˢ B).image g : Finset _) : Set (AdelicGLn.AdelicGL K n)) := by
    rintro _ ⟨γ, ⟨X, hX, Y, hY, q, hq, hγ⟩, rfl⟩
    obtain ⟨γ₀, m, hγm⟩ := count.mem_lat γ.2
    have hm : m ∈ M := hM t X Y q hq γ₀ m (hγm ▸ hγ)
    have h0 : AdelicGLn.diagonal K n γ₀ =
        unipGL X * An.aR K n r t * (c ^ (-m) * q) * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹ := by
      have e1 : AdelicGLn.diagonal K n γ₀ = (γ : AdelicGLn.AdelicGL K n) * c ^ (-m) := by
        rw [hγm, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      rw [e1, hγ]
      have e2 := count.cen_zpow_comm (-m) (q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹)
      simp only [mul_assoc] at e2 ⊢
      rw [e2]
    have hq' : c ^ (-m) * q ∈ Q' := Set.mem_biUnion hm ⟨q, hq, rfl⟩
    have hB : γ₀ ∈ B := by
      rw [Set.Finite.mem_toFinset]
      intro i j
      exact ⟨hfinb t X hX Y hY _ hq' γ₀ h0 i j, fun w => hinfb t ht X hX Y hY _ hq' γ₀ h0 i j w⟩
    rw [Finset.coe_image]
    exact ⟨(m, γ₀), Finset.mem_coe.2 (Finset.mem_product.2 ⟨hm, hB⟩), hγm.symm⟩
  have hB : (B.card : ℝ) ≤ C ^ (n * n) * (1 + β) ^ (d * (n * n)) * Real.exp (2 * An.rho K n r * t) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine hcard.trans ((count.prod_bound n r d hrn.le C β t hC hβ ht).trans (le_of_eq ?_))
    congr 2
    simp only [An.rho, d]
    ring
  have hnat : (((M ×ˢ B).image g).card : ℝ) ≤
      M.card * (C ^ (n * n) * (1 + β) ^ (d * (n * n))) * Real.exp (2 * An.rho K n r * t) := by
    calc (((M ×ˢ B).image g).card : ℝ) ≤ ((M ×ˢ B).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = M.card * B.card := by rw [Finset.card_product, Nat.cast_mul]
      _ ≤ M.card * (C ^ (n * n) * (1 + β) ^ (d * (n * n)) * Real.exp (2 * An.rho K n r * t)) := by gcongr
      _ = _ := by ring
  calc S.encard = (Subtype.val '' S).encard := (Subtype.val_injective.encard_image S).symm
    _ ≤ ((((M ×ˢ B).image g : Finset _) : Set (AdelicGLn.AdelicGL K n))).encard := Set.encard_le_encard hsub
    _ = (((M ×ˢ B).image g).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ _ := by
      have := Nat.le_ceil (M.card * (C ^ (n * n) * (1 + β) ^ (d * (n * n))) * Real.exp (2 * An.rho K n r * t))
      have h2 : ((M ×ˢ B).image g).card ≤ ⌈M.card * (C ^ (n * n) * (1 + β) ^ (d * (n * n))) * Real.exp (2 * An.rho K n r * t)⌉₊ := by
        exact_mod_cast hnat.trans this
      exact_mod_cast h2
