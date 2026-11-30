-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.pair_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:32:20.826056+00:00
-- url     : https://prove2.me/submissions/7eb0e846-9fd3-48b5-984e-2687ccec99ce

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Theorems.hex_2d.hex_30.Thm_CrystallineSemistableComparison_Adic_lsmul_eq
import Theorems.hex_ac.hex_80.Thm_CrystallineSemistableComparison_Adic_tors_of_forall
import Theorems.hex_14.hex_67.Thm_CrystallineSemistableComparison_Adic_cyclic_tors
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_3f.hex_11.Thm_CrystallineSemistableComparison_Adic_IsSys_finite
import Theorems.hex_66.hex_ac.Thm_CrystallineSemistableComparison_Adic_IsSys_ker
import Theorems.hex_e8.hex_c6.Thm_CrystallineSemistableComparison_Adic_IsSys_ml


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.Adic
theorem _root_.solution {A B C : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℤ_[l] (B k)] [∀ k, AddCommGroup (C k)] [∀ k, Module ℤ_[l] (C k)]
    {ρA : ∀ m n, A m →+ A n} {ρB : ∀ m n, B m →+ B n} {ρC : ∀ m n, C m →+ C n}
    {SA : Submodule ℤ_[l] (∀ k, A k)} {SB : Submodule ℤ_[l] (∀ k, B k)} {SC : Submodule ℤ_[l] (∀ k, C k)}
    (hA : IsSys l A ρA) (hB : IsSys l B ρB) (hC : IsSys l C ρC)
    (hSA : ∀ x, x ∈ SA ↔ ∀ k, ρA (k + 1) k (x (k + 1)) = x k)
    (hSB : ∀ x, x ∈ SB ↔ ∀ k, ρB (k + 1) k (x (k + 1)) = x k)
    (hSC : ∀ x, x ∈ SC ↔ ∀ k, ρC (k + 1) k (x (k + 1)) = x k)
    (μ : ∀ k, A k →+ B k →+ C k)
    (hμ : ∀ m n (a : A m) (b : B m), n ≤ m → ρC m n (μ m a b) = μ n (ρA m n a) (ρB m n b))
    (hnd : ∀ k (a : A k), (∀ b, μ k a b = 0) → a = 0)
    (hcyc : ∃ g ∈ SC, ∀ z ∈ SC, ∃ c : ℤ_[l], z = c • g)
    {x : ∀ k, A k} (hx : x ∈ SA)
    (h : ∀ y ∈ SB, ∃ n : ℕ, (l : ℤ_[l]) ^ n • (fun k => μ k (x k) (y k)) = 0) :
    ∃ n : ℕ, (l : ℤ_[l]) ^ n • x = 0 := by
  classical
  have := hA.finite hSA
  obtain ⟨g, hgS, hg⟩ := hcyc
  obtain ⟨N, hN⟩ := cyclic_tors (M := SC) ⟨g, hgS⟩ (fun z => by
    obtain ⟨c, hc⟩ := hg z z.2
    exact ⟨c, Subtype.ext (by simpa using hc)⟩)
  have hN' : ∀ z ∈ SC, (∃ n : ℕ, (l : ℤ_[l]) ^ n • z = 0) → (l : ℤ_[l]) ^ N • z = 0 := by
    rintro z hz ⟨n, hn⟩
    have := hN ⟨z, hz⟩ ⟨n, Subtype.ext (by simpa using hn)⟩
    simpa using congrArg Subtype.val this
  have hP : ∀ y ∈ SB, (fun k => μ k (x k) (y k)) ∈ SC := by
    intro y hy
    rw [hSC]
    intro k
    show ρC (k + 1) k (μ (k + 1) (x (k + 1)) (y (k + 1))) = μ k (x k) (y k)
    rw [hμ _ _ _ _ (Nat.le_succ k), (hSA x).1 hx k, (hSB y).1 hy k]
  set x' := (l : ℤ_[l]) ^ N • x with hx'def
  have hx' : x' ∈ SA := SA.smul_mem _ hx
  have hvan : ∀ y ∈ SB, ∀ k, μ k (x' k) (y k) = 0 := by
    intro y hy k
    have h2 := congrFun (hN' _ (hP y hy) (h y hy)) k
    simp only [Pi.smul_apply, Pi.zero_apply] at h2
    rw [hx'def, Pi.smul_apply, lsmul_eq, map_nsmul, AddMonoidHom.nsmul_apply, ← lsmul_eq]
    exact h2
  have key : ∀ k : ℕ, ∃ w t : SA, (∃ n : ℕ, (l : ℤ_[l]) ^ n • t = 0) ∧
      (⟨x', hx'⟩ : SA) = (l : ℤ_[l]) ^ k • w + t := by
    intro k
    obtain ⟨a, ha⟩ := hB.ml hSB k
    have hz : l ^ a • x' (k + a) = 0 := by
      apply hnd
      intro b
      obtain ⟨y, hy, hyk⟩ := ha b
      have hb0 : ρC (k + a) k (μ (k + a) (x' (k + a)) b) = 0 := by
        rw [hμ _ _ _ _ (Nat.le_add_right k a), hA.compat hSA hx' (Nat.le_add_right k a), ← hyk]
        exact hvan y hy k
      have hbk : ∀ m (z : C m), m = a + k → ρC m k z = 0 → l ^ a • z = 0 := by
        intro m z hm hz0
        subst hm
        exact (hC.bock a k z hz0).1
      rw [map_nsmul, AddMonoidHom.nsmul_apply]
      exact hbk _ _ (Nat.add_comm k a) hb0
    have hw : (l : ℤ_[l]) ^ a • x' ∈ SA := SA.smul_mem _ hx'
    obtain ⟨v, hv, hve⟩ := hA.ker hSA hw (k + a) (by rw [Pi.smul_apply, lsmul_eq]; exact hz)
    refine ⟨⟨v, hv⟩, ⟨x' - (l : ℤ_[l]) ^ k • v, SA.sub_mem hx' (SA.smul_mem _ hv)⟩, ⟨a, ?_⟩, ?_⟩
    · apply Subtype.ext
      show (l : ℤ_[l]) ^ a • (x' - (l : ℤ_[l]) ^ k • v) = 0
      rw [smul_sub, hve, smul_smul, ← pow_add, add_comm a k, sub_self]
    · apply Subtype.ext
      show x' = (l : ℤ_[l]) ^ k • v + (x' - (l : ℤ_[l]) ^ k • v)
      abel
  obtain ⟨n, hn⟩ := tors_of_forall (M := SA) ⟨x', hx'⟩ key
  have hn' : (l : ℤ_[l]) ^ n • x' = 0 := by simpa using congrArg Subtype.val hn
  exact ⟨n + N, by rw [pow_add, mul_smul]; exact hn'⟩
end CrystallineSemistableComparison.Adic
