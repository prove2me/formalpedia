-- Prove2me | solution 1 for MoserTardos.pE_mul_of_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:49:37.129637+00:00
-- url     : https://prove2.me/submissions/35381363-764c-4e89-a4b5-a46f1a031ba0

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Theorems.hex_e2.hex_67.Thm_MoserTardos_pE_split
public import Theorems.hex_ee.hex_80.Thm_MoserTardos_sum_prod_subtype

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
namespace MoserTardos
theorem _root_.solution (hQ : IsPMF Q) (p : κ → Prop) [DecidablePred p] (f g : (κ → α) → ℝ)
    (hf : ∀ T T', (∀ k, p k → T k = T' k) → f T = f T')
    (hg : ∀ T T', (∀ k, ¬ p k → T k = T' k) → g T = g T') :
    pE Q (fun T => f T * g T) = pE Q f * pE Q g := by
  rcases isEmpty_or_nonempty (κ → α) with h | h
  · simp [pE]
  obtain ⟨T₀⟩ := h
  obtain ⟨fA, hfA⟩ : ∃ fA : ({k // p k} → α) → ℝ, ∀ a b, f ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b)) = fA a :=
    ⟨fun a => f ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, ((Equiv.piEquivPiSubtypeProd p (fun _ => α)) T₀).2)), fun a b => hf _ _ fun k hk => by simp [hk]⟩
  obtain ⟨gB, hgB⟩ : ∃ gB : ({k // ¬ p k} → α) → ℝ, ∀ a b, g ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b)) = gB b :=
    ⟨fun b => g ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (((Equiv.piEquivPiSubtypeProd p (fun _ => α)) T₀).1, b)), fun a b => hg _ _ fun k hk => by simp [hk]⟩
  rw [pE_split p, pE_split (Q := Q) p f, pE_split (Q := Q) p g]
  simp only [hfA, hgB]
  have hA := sum_prod_subtype hQ p
  have hB := sum_prod_subtype hQ (fun k => ¬ p k)
  have e1 : ∑ a : ({k // p k} → α), ∑ b : ({k // ¬ p k} → α),
      ((∏ k : {k // p k}, Q k (a k)) * ∏ k : {k // ¬ p k}, Q k (b k)) * (fA a * gB b) =
      (∑ a : ({k // p k} → α), (∏ k : {k // p k}, Q k (a k)) * fA a) *
        ∑ b : ({k // ¬ p k} → α), (∏ k : {k // ¬ p k}, Q k (b k)) * gB b := by
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have e2 : ∑ a : ({k // p k} → α), ∑ b : ({k // ¬ p k} → α),
      ((∏ k : {k // p k}, Q k (a k)) * ∏ k : {k // ¬ p k}, Q k (b k)) * fA a =
      (∑ a : ({k // p k} → α), (∏ k : {k // p k}, Q k (a k)) * fA a) *
        ∑ b : ({k // ¬ p k} → α), ∏ k : {k // ¬ p k}, Q k (b k) := by
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have e3 : ∑ a : ({k // p k} → α), ∑ b : ({k // ¬ p k} → α),
      ((∏ k : {k // p k}, Q k (a k)) * ∏ k : {k // ¬ p k}, Q k (b k)) * gB b =
      (∑ a : ({k // p k} → α), ∏ k : {k // p k}, Q k (a k)) *
        ∑ b : ({k // ¬ p k} → α), (∏ k : {k // ¬ p k}, Q k (b k)) * gB b := by
    rw [Finset.sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e1, e2, e3, hA, hB]
  ring
end MoserTardos
