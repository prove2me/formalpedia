-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagVB.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:21.898692+00:00
-- url     : https://prove2.me/submissions/0927a023-20f2-432b-b01c-29f63635f122

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_0f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
import Theorems.hex_2a.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_exists_gen_of_summand
import Theorems.hex_42.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_exists_basis_of_frame
import Theorems.hex_9f.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_flagStep_mono
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagVB
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.FlagVB
theorem _root_.solution (A : Subring Ω) [IsLocalRing A] (N : Submodule A E) (b₀ : Fin r → E)
    (hfr : ∀ n ≤ r, ∃ m, m = n ∧ ∃ d : Fin m → E, LinearIndependent Ω d ∧
      Submodule.span Ω (Set.range d) = flagStep Ω b₀ n ∧
      N ⊓ (flagStep Ω b₀ n).restrictScalars A = Submodule.span A (Set.range d))
    (hQ : ∀ n, ∃ Q : Submodule A E, Disjoint Q (N ⊓ (flagStep Ω b₀ n).restrictScalars A) ∧
      Q ⊔ (N ⊓ (flagStep Ω b₀ n).restrictScalars A) = N) :
    ∃ c : ℕ → E, (∀ i ≤ r, Submodule.span Ω (c '' Set.Iio i) = flagStep Ω b₀ i) ∧
      N ⊓ (flagStep Ω b₀ r).restrictScalars A = Submodule.span A (c '' Set.Iio r) := by
  classical
  have key : ∀ n, n ≤ r → ∃ c : ℕ → E, (∀ i ≤ n, Submodule.span Ω (c '' Set.Iio i) = flagStep Ω b₀ i) ∧
      N ⊓ (flagStep Ω b₀ n).restrictScalars A = Submodule.span A (c '' Set.Iio n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : flagStep Ω b₀ 0 = ⊥ := by simp [flagStep]
      refine ⟨fun _ => 0, fun i hi => ?_, ?_⟩
      · obtain rfl : i = 0 := by omega
        simp [h0]
      · simp [h0]
    | succ n ih =>
      intro hn
      obtain ⟨c, h1, h2⟩ := ih (by omega)
      obtain ⟨m, hm, d, hd, -, hdA⟩ := hfr n (by omega)
      obtain ⟨m', hm', d', hd', hdΩ', hdA'⟩ := hfr (n + 1) hn
      obtain ⟨Q, hQ1, hQ2⟩ := hQ n
      obtain ⟨bM⟩ := exists_basis_of_frame A hd hdA
      obtain ⟨bM'⟩ := exists_basis_of_frame A hd' hdA'
      have hle : flagStep Ω b₀ n ≤ flagStep Ω b₀ (n + 1) := flagStep_mono b₀ (Nat.le_succ n)
      have hMM : N ⊓ (flagStep Ω b₀ n).restrictScalars A ≤ N ⊓ (flagStep Ω b₀ (n + 1)).restrictScalars A :=
        inf_le_inf_left _ (fun x hx => hle hx)
      have hM' : N ⊓ (flagStep Ω b₀ (n + 1)).restrictScalars A ≤
          Q ⊔ (N ⊓ (flagStep Ω b₀ n).restrictScalars A) := by
        rw [hQ2]
        exact inf_le_left
      obtain ⟨e, he, hgen⟩ := exists_gen_of_summand hMM hM' hQ1 (by omega) bM bM'
      have himg : ∀ i ≤ n, Function.update c n e '' Set.Iio i = c '' Set.Iio i := fun i hi =>
        Set.image_congr fun k hk => Function.update_of_ne (by
          have : k < i := hk
          omega) _ _
      have himg' : Function.update c n e '' Set.Iio (n + 1) = insert e (c '' Set.Iio n) := by
        have : Set.Iio (n + 1) = insert n (Set.Iio n) := by
          ext k
          simp only [Set.mem_Iio, Set.mem_insert_iff]
          omega
        rw [this, Set.image_insert_eq, Function.update_self, himg n le_rfl]
      refine ⟨Function.update c n e, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · rw [himg i (by omega), h1 i (by omega)]
        · obtain rfl : i = n + 1 := by omega
          rw [himg', Submodule.span_insert, h1 n le_rfl]
          apply le_antisymm
          · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 he.2) hle
          · rw [← hdΩ', Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            have hk : d' k ∈ N ⊓ (flagStep Ω b₀ (n + 1)).restrictScalars A := by
              rw [hdA']
              exact Submodule.subset_span ⟨k, rfl⟩
            rw [hgen] at hk
            obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hk
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
            rw [← hyz]
            refine add_mem (Submodule.mem_sup_right hy.2) (Submodule.mem_sup_left ?_)
            exact Submodule.smul_mem _ (a : Ω) (Submodule.mem_span_singleton_self e)
      · rw [himg', Submodule.span_insert, ← h2, hgen, sup_comm]
  obtain ⟨c, h1, h2⟩ := key r le_rfl
  exact ⟨c, h1, h2⟩
end GlobalTheory.CompanionTheory.Ar.FlagVB
