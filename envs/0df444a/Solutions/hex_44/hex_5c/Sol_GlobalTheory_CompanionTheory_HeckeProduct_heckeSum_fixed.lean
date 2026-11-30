-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeProduct.heckeSum_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:53:02.843769+00:00
-- url     : https://prove2.me/submissions/25a39a4e-9eb9-4efd-bfc4-8d055574aee6

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_7a.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTriple
import Theorems.hex_a5.hex_45.Thm_GlobalTheory_CompanionTheory_HeckeProduct_out_invariant
import Theorems.hex_b3.hex_23.Thm_GlobalTheory_CompanionTheory_HeckeProduct_term_support_subset
import Theorems.hex_5a.hex_a3.Thm_GlobalTheory_CompanionTheory_HeckeProduct_heckeSum_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeProduct
variable {G M V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ G V) (K : Subgroup G) {f : G → ℂ}
namespace GlobalTheory.CompanionTheory.HeckeProduct
theorem _root_.solution (hf : (Function.support fun q : G ⧸ K => f q.out).Finite)
    (hl : ∀ k ∈ K, ∀ g, f (k * g) = f g) (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g)
    (u : V) (hu : ∀ k ∈ K, π k u = u) (k : G) (hk : k ∈ K) :
    π k (heckeSum π K f u) = heckeSum π K f u := by
  have hF : ∀ g, ∀ c ∈ K, (fun g => f g • π g u) (g * c) = (fun g => f g • π g u) g := by
    intro g c hc
    simp only [map_mul, Module.End.mul_apply, hu c hc, hr c hc]
  have key : ∀ q : G ⧸ K, π k (f q.out • π q.out u)
      = (fun q : G ⧸ K => f q.out • π q.out u) ((MulAction.toPerm k : Equiv.Perm (G ⧸ K)) q) := by
    intro q
    have hq : (MulAction.toPerm k : Equiv.Perm (G ⧸ K)) q = ((k * q.out : G) : G ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h1 := out_invariant K (fun g => f g • π g u) hF (k * q.out)
    simp only [hq]
    rw [h1, map_smul, hl k hk, map_mul, Module.End.mul_apply]
  have h2 : π k (heckeSum π K f u) = ∑ᶠ q : G ⧸ K, π k (f q.out • π q.out u) := by
    rw [heckeSum_eq_sum π K hf, map_sum]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro q hq
    refine term_support_subset π K hf u ?_
    intro h0
    exact hq (by simp only [h0, map_zero])
  rw [h2, finsum_congr key]
  exact finsum_comp_equiv (f := fun q : G ⧸ K => f q.out • π q.out u)
    (MulAction.toPerm k : Equiv.Perm (G ⧸ K))
end GlobalTheory.CompanionTheory.HeckeProduct
