-- Prove2me | solution 1 for MoserTardos.pProb_comp_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:53:13.483132+00:00
-- url     : https://prove2.me/submissions/49324862-5988-41cb-871b-4cd5c95de474

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Theorems.hex_e2.hex_67.Thm_MoserTardos_pE_split
public import Theorems.hex_ee.hex_80.Thm_MoserTardos_sum_prod_subtype
public import Theorems.hex_4e.hex_c8.Thm_MoserTardos_Pseudorandom_pProb_equiv


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
namespace MoserTardos
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (hQ : IsPMF Q)
    (g : ι → κ) (hg : Function.Injective g) (S : (ι → α) → Prop) :
    pProb Q (fun T => S (T ∘ g)) = pProb (fun i => Q (g i)) S := by
  classical
  let p : κ → Prop := fun k => ∃ i, g i = k
  let e' : ι ≃ {k // p k} :=
    { toFun := fun i => ⟨g i, i, rfl⟩
      invFun := fun r => Classical.choose r.2
      left_inv := fun i => hg (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', g i' = g i))
      right_inv := fun r => Subtype.ext (Classical.choose_spec r.2) }
  rw [_root_.Pseudorandom.pProb_equiv e' (fun i => Q (g i)) S]
  have hQe : (fun r : {k // p k} => Q (g (e'.symm r))) = fun r => Q r.1 := by
    funext r
    have := congrArg Subtype.val (e'.apply_symm_apply r)
    exact congrArg Q this
  rw [hQe]
  unfold pProb
  rw [pE_split p]
  have hF : ∀ (a : {k // p k} → α) (b : {k // ¬ p k} → α),
      (if S ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b) ∘ g)
        then (1 : ℝ) else 0) = if S (a ∘ e') then 1 else 0 := by
    intro a b
    have : (Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b) ∘ g = a ∘ e' := by
      funext i
      show (if h : p (g i) then a ⟨g i, h⟩ else b ⟨g i, h⟩) = a ⟨g i, i, rfl⟩
      rw [dif_pos ⟨i, rfl⟩]
    rw [this]
  simp only [hF]
  have hB := sum_prod_subtype hQ (fun k => ¬ p k)
  unfold pE pw
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hB, mul_one]
end MoserTardos
