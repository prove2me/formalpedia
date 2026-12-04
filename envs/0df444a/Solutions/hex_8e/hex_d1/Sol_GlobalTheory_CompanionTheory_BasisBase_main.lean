-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasisBase.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:07:43.8283+00:00
-- url     : https://prove2.me/submissions/88e94290-9bda-4ce6-b86d-63d9e25c357c

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Theorems.hex_46.hex_dd.Thm_GlobalTheory_CompanionTheory_BasisBase_core_basis
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_CompanionTheory_BasisBase_core_filt
import Theorems.hex_7c.hex_a7.Thm_GlobalTheory_CompanionTheory_BasisBase_zK_transport
import Theorems.hex_ea.hex_52.Thm_GlobalTheory_CompanionTheory_BasisBase_quoM_bij
import Theorems.hex_35.hex_07.Thm_GlobalTheory_CompanionTheory_BasisBase_tfbase_K
import Theorems.hex_55.hex_21.Thm_GlobalTheory_CompanionTheory_BasisBase_tfbase_B
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6f.hex_4c.Thm_GlobalTheory_T_graded_splitting_over_field
import Theorems.hex_78.hex_36.Thm_GlobalTheory_T_quotient_filtration_bijective_of_cover
import Theorems.hex_5a.hex_59.Thm_GlobalTheory_T_scalar_multiplication_shifts_filtration
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_T_smooth_pull_basis_filtration
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'
namespace GlobalTheory.CompanionTheory.BasisBase
theorem _root_.solution : BcOn False → KH.KIso → BasisB := by
  intro hB hK K B _ _ _ _ I γ s m hm hms X q U hU 𝒱 h𝒱 j a bs
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hone : (1 : B) ∈ pdP γ 0 := Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
    rw [hm] at hone
    have hsub : Subsingleton B := subsingleton_of_zero_eq_one ((Ideal.mem_bot.1 hone).symm)
    have hW : ∀ w : HO (TS γ q 1 s 𝒱) j, w = 0 := fun w => by
      have : (1 : B) • w = (0 : B) • w := by rw [Subsingleton.elim (1 : B) 0]
      rwa [one_smul, zero_smul] at this
    refine ⟨fun w => ⟨fun _ => 0, ?_, fun y _ => Subsingleton.elim _ _⟩, fun r hr g hg c φ hφ => ?_⟩
    · exact (hW _).trans (hW _).symm
    · rw [Subsingleton.elim (∑ t, g t * algebraMap K B (φ (bs t))) 0]
      exact Ideal.zero_mem _
  obtain ⟨S⟩ := GlobalTheory.T.graded_splitting_over_field (K := K) γ m hm
  have hs : 1 ≤ s := hm0.trans_le hms
  have hsB : pdP γ s = ⊥ := le_bot_iff.1 (hm ▸ Ideal.span_mono fun _ ⟨l, hl, hr, hz⟩ => ⟨l, hl, hms.trans hr, hz⟩)
  have hO : TFBase (dividedPowersBot K) 1 s := tfbase_K hs
  have hA : TFBase γ 1 s := tfbase_B (K := K) γ hsB
  have hd : ∀ α, U.d α < s := fun α => by have := hU α; omega
  have LC := fun (i : Fin m) n r => GlobalTheory.T.scalar_multiplication_shifts_filtration (O := K) γ q 1 s 𝒱 i (S.ν i n) (S.mem i n) r
  have T := fun (r : ℕ) (hr : r ≤ s) => hB γ 1 s m hO hA S q 𝒱 (Or.inr ⟨not_false, ⟨U⟩, h𝒱⟩) 0 r (by positivity)
    (by exact_mod_cast hr) (fun i n => LC i n 0) (fun i n => LC i n r) j
  have hne : ∀ i : Fin m, (0 : ℤ) - (i : ℕ) ≤ 0 := fun i => by omega
  refine ⟨fun w => ?_, ?_⟩
  · refine core_basis S (fun i => zK q (TO q 1 s 𝒱) (0 - (i : ℕ)) (s - (i : ℕ)) (hne i) j) (muB γ q 1 s 𝒱 j)
      (quoM (TS γ q 1 s 𝒱) s j).toAddMonoidHom (T s le_rfl) (fun i n x => GlobalTheory.T.smooth_pull_basis_filtration γ q 1 s 𝒱 _ _ _ _ _ _ _ j x) bs
      (fun i => ?_) (quoM_bij _ s (fun T hT => hT.1.1) j) w
    obtain ⟨E, hE⟩ := zK_transport q (TO q 1 s 𝒱) (0 - (i : ℕ)) (s - (i : ℕ)) (hne i) j
    have hb : Function.Bijective (quoK q (KS q s 𝒱) ((s - (i : ℕ) : ℕ) : ℤ) j) :=
      GlobalTheory.T.quotient_filtration_bijective_of_cover hK q U s (s - i) (fun α => by have := hU α; have := i.2; omega) (by omega) 𝒱 h𝒱 j
    have e1 : (((s - (i : ℕ) : ℕ) : ℤ)) = (s : ℤ) - (i : ℕ) := by have := i.2; omega
    rw [e1] at hb
    have : E ∘ (zK q (TO q 1 s 𝒱) (0 - (i : ℕ)) (s - (i : ℕ)) (hne i) j) = quoK q (KS q s 𝒱) ((s : ℤ) - (i : ℕ)) j :=
      funext hE
    exact (Function.Bijective.of_comp_iff' E.bijective _).1 (this ▸ hb)
  · intro r hr g hg c φ hφ
    refine core_filt S (fun i => zK q (TO q 1 s 𝒱) (0 - (i : ℕ)) (r - (i : ℕ)) (hne i) j) (muB γ q 1 s 𝒱 j)
      (quoM (TS γ q 1 s 𝒱) r j).toAddMonoidHom (T r hr) (fun i n x => GlobalTheory.T.smooth_pull_basis_filtration γ q 1 s 𝒱 _ _ _ _ _ _ _ j x) bs φ (r - c)
      (fun i => ?_) g hg
    by_cases hi : r - c ≤ (i : ℕ)
    · exact Or.inl hi
    refine Or.inr fun x hx => hφ x ?_
    obtain ⟨E, hE⟩ := zK_transport q (TO q 1 s 𝒱) (0 - (i : ℕ)) (r - (i : ℕ)) (hne i) j
    have h0 : quoK q (KS q s 𝒱) ((r - (i : ℕ) : ℕ) : ℤ) j x = 0 := by
      have e1 : (((r - (i : ℕ) : ℕ) : ℤ)) = (r : ℤ) - (i : ℕ) := by omega
      rw [e1, ← hE x, hx, map_zero]
    have h1 := ((hK q U s hd 𝒱 h𝒱 j).2 (r - i) (by omega) x).2 h0
    exact GlobalTheory.LogCris.fil_anti _ _ (by omega) h1
end GlobalTheory.CompanionTheory.BasisBase
