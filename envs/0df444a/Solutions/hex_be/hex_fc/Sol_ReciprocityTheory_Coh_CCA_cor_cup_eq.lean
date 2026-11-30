-- Prove2me | solution 1 for ReciprocityTheory.Coh.CCA.cor_cup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:51:12.402347+00:00
-- url     : https://prove2.me/submissions/4233f6a6-891c-4c8d-ace0-8b55fb21183f

import Definitions.hex_9f.hex_7f.Def_ReciprocityTheory_GroupCohomology_CupCorA
import Definitions.hex_bb.hex_c9.Def_ReciprocityTheory_GroupCohomology_CupCorB
import Theorems.hex_8d.hex_5f.Thm_ReciprocityTheory_Coh_CCA_pp_of_one
import Theorems.hex_3d.hex_4d.Thm_ReciprocityTheory_Coh_CCA_resSub_rho_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh ReciprocityTheory.Coh.CCA
open ReciprocityTheory.Gal Cx Function
noncomputable section
universe u
variable {R : Type u} [CommRing R]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M N P : TRep R G}
  (U : Subgroup G) [U.FiniteIndex]
namespace ReciprocityTheory.Coh.CCA
theorem _root_.solution (b : Pairing M N P) (bU : Pairing (M.resSub U) (N.resSub U) (P.resSub U))
    (hb : bU.β = b.β) (p q : ℕ) (f : (Fin p → U) → M.V) (f' : (Fin q → G) → N.V) (g : Fin (p + q) → G) :
    corFun P U (p + q) (cupFun bU p q f (fun h => f' fun i => (h i : G))) g =
      normF P U (p + q) (hcup b.β p q (fun x => homz (M.resSub U).rho p f (fun i => retr U (x i)))
        (fun x => homz N.rho q f' (fun i => (retr U (x i) : G)))) (Fin.partialProd g) := by
  haveI : Finite (Quotient (QuotientGroup.rightRel U)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel U).symm
  haveI := Fintype.ofFinite (Quotient (QuotientGroup.rightRel U))
  have hr1 : ∀ c : Quotient (QuotientGroup.rightRel U), retr U c.out = 1 := by
    intro c
    apply Subtype.ext
    show c.out * (⟦c.out⟧ : Quotient (QuotientGroup.rightRel U)).out⁻¹ = 1
    rw [Quotient.out_eq, mul_inv_cancel]
  have h0 : Fin.partialProd g ⟨0, by omega⟩ = 1 := Fin.partialProd_zero g
  unfold cupFun corFun normF
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hcup, homz, Fin.coe_castSucc, Fin.val_succ, Fin.val_zero, add_zero, hb]
  have hprod : (List.ofFn fun i : Fin p =>
      (retr U (c.out * Fin.partialProd g (Fin.castAdd q i).castSucc))⁻¹ *
        retr U (c.out * Fin.partialProd g (Fin.castAdd q i).succ)).prod =
      retr U (c.out * Fin.partialProd g ⟨p, by omega⟩) := by
    have h1 := pp_of_one (fun k : Fin (p + 1) => retr U (c.out * Fin.partialProd g ⟨k, by omega⟩))
      (by show retr U (c.out * Fin.partialProd g ⟨0, by omega⟩) = 1; rw [h0, mul_one, hr1])
      (Fin.last p)
    refine Eq.trans ?_ h1
    simp only [Fin.partialProd, Fin.val_last]
    rw [List.take_of_length_le (by simp)]
    rfl
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hprod, h0, mul_one, hr1]
  erw [resSub_rho_one]
  rfl
end ReciprocityTheory.Coh.CCA
