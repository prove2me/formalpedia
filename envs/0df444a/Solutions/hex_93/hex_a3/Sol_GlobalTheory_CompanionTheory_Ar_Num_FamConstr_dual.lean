-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamConstr.dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:11:59.083249+00:00
-- url     : https://prove2.me/submissions/34ea52df-bd9e-4b13-a5db-27f69385d35f

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_mem_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable (o : Type) [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
variable {x : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.FamConstr
theorem _root_.solution {m : ℕ} {L : (∀ k, ι k) → AddSubgroup (Fin m → Ω)} (hL : IsLatFamily o x L)
    (hfg : ∀ c, mseg x c ≠ 0 → ∃ S : Finset (Fin m → Ω), (S : Set (Fin m → Ω)) ⊆ L c ∧
      L c ≤ spanOver (chartRing o (mseg x) c) (S : Set (Fin m → Ω))) :
    IsLatFamily o x fun c => dotDual (chartRing o (mseg x) c) (L c) := by
  refine ⟨fun c hc a ha v hv => ?_, fun c t hc ht v hv => ?_⟩
  · refine (mem_dual o _ _ _).2 fun l hl => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_mem ha ((mem_dual o _ _ _).1 hv l hl)
  · obtain ⟨S, hS, hspan⟩ := hfg t ht
    have hu : mseg x c / mseg x t ∈ chartRing o (mseg x) t :=
      ReciprocityTheory.ChartRestriction.G.Geo.div_mem_chartRing (o := o) (mseg x) t c
    have key : ∀ g ∈ S, ∃ k : ℕ, (mseg x c / mseg x t) ^ k * (g ⬝ᵥ v) ∈ chartRing o (mseg x) t := by
      intro g hg
      obtain ⟨m', hm'⟩ := hL.2 t c ht hc g (hS hg)
      have h1 := (mem_dual o _ _ _).1 hv _ hm'
      rw [smul_dotProduct, smul_eq_mul] at h1
      obtain ⟨k, hk⟩ := ReciprocityTheory.ChartRestriction.G.Geo.exists_pow_mul_mem_chartRing (o := o) (mseg x) c t hc h1
      refine ⟨k, ?_⟩
      have h2 := mul_mem (pow_mem hu m') hk
      have e1 : (mseg x c / mseg x t) ^ m' * (mseg x t / mseg x c) ^ m' = 1 := by
        rw [← mul_pow, div_mul_div_comm, mul_comm (mseg x c), div_self (mul_ne_zero ht hc), one_pow]
      have e : (mseg x c / mseg x t) ^ m' * ((mseg x c / mseg x t) ^ k *
          ((mseg x t / mseg x c) ^ m' * (g ⬝ᵥ v))) = (mseg x c / mseg x t) ^ k * (g ⬝ᵥ v) := by
        calc _ = ((mseg x c / mseg x t) ^ m' * (mseg x t / mseg x c) ^ m') *
              ((mseg x c / mseg x t) ^ k * (g ⬝ᵥ v)) := by ring
          _ = _ := by rw [e1, one_mul]
      rwa [e] at h2
    choose! k hk using key
    have hall : ∀ l' ∈ spanOver (chartRing o (mseg x) t) (S : Set (Fin m → Ω)),
        l' ⬝ᵥ ((mseg x c / mseg x t) ^ (∑ g ∈ S, k g) • v) ∈ chartRing o (mseg x) t := by
      intro l' hl'
      unfold spanOver at hl'
      induction hl' using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a, ha, e, he, rfl⟩ := hy
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        refine mul_mem ha ?_
        have hle : k e ≤ ∑ g ∈ S, k g := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) he
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
        exact mul_mem (pow_mem hu _) (hk e he)
      | zero =>
        rw [zero_dotProduct]
        exact zero_mem _
      | add a b _ _ ha hb =>
        rw [add_dotProduct]
        exact add_mem ha hb
      | neg a _ ha =>
        rw [neg_dotProduct]
        exact neg_mem ha
    exact ⟨∑ g ∈ S, k g, (mem_dual o _ _ _).2 fun l hl => hall l (hspan hl)⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamConstr
