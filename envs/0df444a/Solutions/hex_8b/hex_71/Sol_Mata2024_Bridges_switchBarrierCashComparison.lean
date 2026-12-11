-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierCashComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:45:49.163138+00:00
-- url     : https://prove2.me/submissions/b8de004f-c3c7-4296-b467-4c8d42aeef14

import Theorems.hex_11.hex_a7.Thm_Mata2024_Bridges_switchBarrierMatchesCanonical
import Theorems.hex_1f.hex_a8.Thm_Mata2024_Bridges_canonicalLegAllOrder
import Theorems.hex_49.hex_ce.Thm_Mata2024_Bridges_canonicalLegLeftOrder
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x y : ℝ) (hxy : x ≤ y) (b : E → ℝ) (hb : Barriers S b)
    (π ρ : Policy Ω) (hπ : IsSwitchBarrier S i b x π) (hρ : IsSwitchBarrier S i b y ρ) :
    ∀ᵐ ω ∂S.Pmap i, ∀ t,
      π.L t ω ≤ ρ.L t ω ∧ ρ.R t ω ≤ π.R t ω ∧
      switchReserve S x π t ω ≤ switchReserve S y ρ t ω := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  filter_upwards [Mata2024.Bridges.switchBarrierMatchesCanonical S hS i x b hb π hπ,
    Mata2024.Bridges.switchBarrierMatchesCanonical S hS i y b hb ρ hρ,
    hVar,hCad i,hSteps i,Mata2024.Bridges.switchEpochBracket S hS i] with ω hx hy hV hC hp hE
  let τ (n : ℕ) := (epoch S n ω : ℝ)
  let d (n : ℕ) := τ (n+1)-τ n
  let J (n : ℕ) := S.state n ω
  let W (n : ℕ) := S.driver (n,J n) ω
  let G (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
  let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (G n z) (b (J n)) (s.toNNReal : ℝ)
    else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
  let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (G n z) (b (J n)) (s.toNNReal : ℝ)
    else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
  let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
  let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
  let Z (z : ℝ) : ℕ → ℝ := Nat.rec z (fun n q => q+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n q+r n q)
  have bd (n : ℕ) : 0 < b (J n) ∨ b (J n) = 0 ∧ LocallyBoundedVariationOn (W n) univ :=
    (hb (J n)).imp id (fun hz => ⟨hz.1,hV n (J n) hz.2⟩)
  have hLeft (n : ℕ) (u v : ℝ) (huv : u ≤ v) :
      l n u ≤ l n v ∧ r n v ≤ r n u ∧ u-l n u+r n u ≤ v-l n v+r n v := by
    have hpos : 0 < d n := sub_pos.mpr (by exact_mod_cast hE.1 (Nat.lt_succ_self n))
    exact Mata2024.Bridges.canonicalLegLeftOrder (W n) (hC n (J n)).1 (hC n (J n)).2
      (b (J n)) u v (bd n) huv (d n) hpos
  have hZ (n : ℕ) : Z x n ≤ Z y n := by
    induction n with
    | zero => exact hxy
    | succ n ih =>
      have H := (hLeft n _ _ ih).2.2
      change Z x n+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n (Z x n)+r n (Z x n) ≤ _ + _ + _ - _ + _
      change _ ≤ Z y n+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n (Z y n)+r n (Z y n)
      linarith
  have hLS (n : ℕ) : (∑ j ∈ Finset.range n,l j (Z x j)) ≤ ∑ j ∈ Finset.range n,l j (Z y j) :=
    Finset.sum_le_sum (fun j _ => (hLeft j _ _ (hZ j)).1)
  have hRS (n : ℕ) : (∑ j ∈ Finset.range n,r j (Z y j)) ≤ ∑ j ∈ Finset.range n,r j (Z x j) :=
    Finset.sum_le_sum (fun j _ => (hLeft j _ _ (hZ j)).2.1)
  have hBalance (z : ℝ) (n : ℕ) :
      Z z n = z + (∑ j ∈ Finset.range n, (W j (d j).toNNReal+S.mark (j,J j,J (j+1)) ω)) -
        (∑ j ∈ Finset.range n,l j (Z z j)) + ∑ j ∈ Finset.range n,r j (Z z j) := by
    induction n with
    | zero => simp [Z]
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      change Z z n+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n (Z z n)+r n (Z z n) = _
      nth_rw 1 [ih]
      ring
  intro t
  let n := segmentIndex S t ω
  let u := (t:ℝ)-τ n
  have hv : 0 ≤ b (J n) := (bd n).elim (fun h => h.le) (fun h => h.1.symm.le)
  have ho := Mata2024.Bridges.canonicalLegAllOrder (W n) (hC n (J n)).1 (hC n (J n)).2
      (b (J n)) (Z x n) (Z y n) hv (hZ n) u.toNNReal
  have hoc : CL n (Z x n) u ≤ CL n (Z y n) u ∧ CR n (Z y n) u ≤ CR n (Z x n) u ∧
      Z x n-CL n (Z x n) u+CR n (Z x n) u ≤ Z y n-CL n (Z y n) u+CR n (Z y n) u := by
    refine ⟨ho.1,ho.2.1,?_⟩
    have H := ho.2.2
    change Z x n+W n u.toNNReal-CL n (Z x n) u+CR n (Z x n) u ≤
      Z y n+W n u.toNNReal-CL n (Z y n) u+CR n (Z y n) u at H
    linarith
  have hx' : π.L t ω = (∑ j ∈ Finset.range n,l j (Z x j)) + CL n (Z x n) u ∧
      π.R t ω = (∑ j ∈ Finset.range n,r j (Z x j)) + CR n (Z x n) u := hx t
  have hy' : ρ.L t ω = (∑ j ∈ Finset.range n,l j (Z y j)) + CL n (Z y n) u ∧
      ρ.R t ω = (∑ j ∈ Finset.range n,r j (Z y j)) + CR n (Z y n) u := hy t
  refine ⟨by rw [hx'.1,hy'.1]; exact add_le_add (hLS n) hoc.1,
    by rw [hx'.2,hy'.2]; exact add_le_add (hRS n) hoc.2.1,?_⟩
  unfold switchReserve
  rw [hx'.1,hx'.2,hy'.1,hy'.2]
  have hc := hoc.2.2
  nth_rw 1 [hBalance x n] at hc
  nth_rw 1 [hBalance y n] at hc
  linarith
