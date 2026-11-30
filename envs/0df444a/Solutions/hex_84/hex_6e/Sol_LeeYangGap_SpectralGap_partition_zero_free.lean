-- Prove2me | solution 1 for LeeYangGap.SpectralGap.partition_zero_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:18:46.707463+00:00
-- url     : https://prove2.me/submissions/828b3eed-5705-40ca-9083-b0fb4428c922

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_7e.hex_b0.Thm_LeeYangGap_SpectralGap_layer_gram_LY
import Theorems.hex_9f.hex_23.Thm_LeeYangGap_SpectralGap_asano_product
import Theorems.hex_47.hex_c2.Thm_LeeYangGap_SpectralGap_asano_trace
import Theorems.hex_5f.hex_96.Thm_LeeYangGap_SpectralGap_trotterPartition_eval
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace GRAMaux2

theorem prod_sandwich {n : ℕ} (L : QOp n) :
    ∀ (rest : List (QOp n)) (d : QOp n),
      ((d :: rest).map (fun D => L * D * Lᴴ)).prod =
        L * d * (rest.map (fun D => Lᴴ * L * D)).prod * Lᴴ := by
  intro rest
  induction rest with
  | nil => intro d; simp
  | cons d1 r ih =>
    intro d
    rw [List.map_cons, List.prod_cons, ih d1]
    simp only [List.map_cons, List.prod_cons]
    simp only [mul_assoc]

theorem chain_LY {n : ℕ} (Q : QOp n) (hQ : IsLY Q) :
    ∀ rest : List (QOp n), (∀ d ∈ rest, ∃ v : Fin n → ℂ, (∀ i, ‖v i‖ < 1) ∧ d = diagWeight v) →
      IsLY ((rest.map (fun D => Q * D)).prod * Q) := by
  intro rest
  induction rest with
  | nil => intro _; simpa using hQ
  | cons d r ih =>
    intro hr
    obtain ⟨v, hv, rfl⟩ := hr d List.mem_cons_self
    have h1 := ih (fun d' hd' => hr d' (List.mem_cons_of_mem _ hd'))
    have := asano_product Q _ hQ h1 v hv
    simpa [mul_assoc] using this

end GRAMaux2

open GRAMaux2 in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (β : ℝ) (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) (hy : ∀ l, ‖y l‖ < 1) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) ∧
    trotterPartition B β M y ≠ 0 := by
  refine ⟨trotterPartition_eval B β M hM y, ?_⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  set L := layerL B (stepSize β (M' + 1)) with hLdef
  set Q := Lᴴ * L with hQdef
  have hQ : IsLY Q := layer_gram_LY B hLY _ (by unfold stepSize; positivity)
  have hlist : List.ofFn (fun m : Fin (M' + 1) => L * layerD y m * Lᴴ) =
      (layerD y 0 :: List.ofFn (fun i : Fin M' => layerD y i.succ)).map (fun D => L * D * Lᴴ) := by
    rw [List.ofFn_succ]; simp [List.map_ofFn, Function.comp_def]
  have key : ∀ X : QOp n, Matrix.trace (L * X * Lᴴ) = Matrix.trace (X * Q) := by
    intro X; rw [mul_assoc, Matrix.trace_mul_comm, hQdef, mul_assoc]
  have hZ : trotterPartition B β (M' + 1) y =
      Matrix.trace (layerD y 0 * ((List.ofFn (fun i : Fin M' => layerD y i.succ)).map
        (fun D => Q * D)).prod * Q) := by
    unfold trotterPartition
    simp only []
    rw [← hLdef, hlist, prod_sandwich, mul_assoc L (layerD y 0), key]
  rw [hZ, mul_assoc]
  have hd : ∀ m : Fin (M' + 1), layerD y m = diagWeight (fun i => y (i, m)) := fun m => rfl
  have hK := chain_LY Q hQ (List.ofFn (fun i : Fin M' => layerD y i.succ)) (by
    intro d hdm
    rw [List.mem_ofFn] at hdm
    obtain ⟨i, rfl⟩ := hdm
    exact ⟨fun j => y (j, i.succ), fun j => hy _, hd _⟩)
  exact asano_trace _ hK (fun i => y (i, 0)) (fun i => hy _)
