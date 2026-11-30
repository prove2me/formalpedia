-- Prove2me | solution 1 for AgnosticTNS.Aux.C610.corollary_6_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:48:23.585525+00:00
-- url     : https://prove2.me/submissions/082659ca-a8f9-4910-8546-7bf1abd909a7

import Mathlib
import Theorems.hex_87.hex_80.Thm_AgnosticTNS_Supplement_theorem_6_8

namespace AgnosticTNS.Aux.C610pf
open AgnosticTNS AgnosticTNS.Supplement

lemma extW_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) (χ : ℕ) (hχ : 1 ≤ χ)
    (hw : ∀ e, 1 ≤ w e ∧ w e ≤ χ) (f : Sym2 (Fin n)) : 1 ≤ extW G w f ∧ extW G w f ≤ χ := by
  unfold extW
  split_ifs with h
  · exact hw _
  · exact ⟨le_rfl, hχ⟩

lemma weight_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (x y z : Fin n) (hxy : G.Adj x y)
    (χ : ℕ) (w : G.edgeSet → ℕ) (hw : ∀ e, 1 ≤ w e ∧ w e ≤ χ)
    (f : (rerouteGraph G x y z).edgeSet) :
    1 ≤ rerouteWeight G w x y z f ∧ rerouteWeight G w x y z f ≤ χ ^ 2 := by
  have hχ : 1 ≤ χ := le_trans (hw ⟨s(x, y), hxy⟩).1 (hw ⟨s(x, y), hxy⟩).2
  have hb := extW_bounds G w χ hχ hw
  have hχ2 : χ ≤ χ ^ 2 := by nlinarith
  unfold rerouteWeight
  split_ifs
  · exact ⟨one_le_mul (hb _).1 (hb _).1, by rw [sq]; exact Nat.mul_le_mul (hb _).2 (hb _).2⟩
  · exact ⟨one_le_mul (hb _).1 (hb _).1, by rw [sq]; exact Nat.mul_le_mul (hb _).2 (hb _).2⟩
  · exact ⟨(hb _).1, le_trans (hb _).2 hχ2⟩

end AgnosticTNS.Aux.C610pf

open AgnosticTNS AgnosticTNS.Supplement

theorem solution (n d : ℕ) (G : SimpleGraph (Fin n)) (x y z : Fin n) (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (∀ w : G.edgeSet → ℕ, TNS d G w ⊆ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z)) ∧
    (∀ (χ : ℕ) (w : G.edgeSet → ℕ), (∀ e, 1 ≤ w e ∧ w e ≤ χ) →
      ∀ f, 1 ≤ rerouteWeight G w x y z f ∧ rerouteWeight G w x y z f ≤ χ ^ 2) ∧
    (∀ χ : ℕ, TNSchi d G χ ⊆ TNSchi d (rerouteGraph G x y z) (χ ^ 2)) := by
  have h1 : ∀ w : G.edgeSet → ℕ,
      TNS d G w ⊆ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z) :=
    fun w ψ hψ => (theorem_6_8 n d G w ψ hψ x y z hxy hzx hzy).1
  refine ⟨h1, fun χ w hw f => AgnosticTNS.Aux.C610pf.weight_bounds G x y z hxy χ w hw f, ?_⟩
  intro χ ψ hψ
  simp only [TNSchi, Set.mem_iUnion] at hψ ⊢
  obtain ⟨w, hw, hψ⟩ := hψ
  exact ⟨rerouteWeight G w x y z,
    fun f => AgnosticTNS.Aux.C610pf.weight_bounds G x y z hxy χ w hw f, h1 w hψ⟩
