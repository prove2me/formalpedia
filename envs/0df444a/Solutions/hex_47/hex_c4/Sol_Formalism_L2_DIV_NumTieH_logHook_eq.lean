-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.logHook_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:37:18.056893+00:00
-- url     : https://prove2.me/submissions/50d731b5-fead-40e1-a455-102d419d0a98

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_4d.hex_e7.Thm_Formalism_L2_DIV_NumTieH_apN_cast
import Theorems.hex_5b.hex_05.Thm_Formalism_L2_DIV_NumTieH_apN_ge
import Theorems.hex_3b.hex_fb.Thm_Formalism_L2_DIV_NumTieH_apN_anti
import Theorems.hex_ef.hex_92.Thm_Formalism_MainNotions_DIV_HookProducts_hookProd_mul_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.NumTieH
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (z : Bool × HH D) :
    (ofRecord D L Del h0).logHook j z = DV.logHook (D.R.sigW j).1 (DV.aPlus D j (tauPl D z)) := by
  set p := (D.R.sigW j).1 with hp
  set A := (ofRecord D L Del h0).apN j z with hA
  have hH := Formalism.MainNotions.DIV.HookProducts.hookProd_mul_prod p A (fun i hi => apN_ge D L Del h0 h1 hj z hi) (fun i l hil hl => apN_anti D L Del h0 h1 hj z hil hl)
  have hdiag : (ofRecord D L Del h0).apDiag j z =
      YoungDiagram.ofRowLens (((List.range p).map A).insertionSort (· ≥ ·)) List.sortedGE_insertionSort := rfl
  set μ := YoungDiagram.ofRowLens (((List.range p).map A).insertionSort (· ≥ ·)) List.sortedGE_insertionSort with hμ
  have hR : (Formalism.LatticeIndexTer.hookProd μ : ℝ) * ∏ i ∈ Finset.range p, ∏ l ∈ Finset.Ioo i p, ((A i + l - A l - i : ℕ) : ℝ) =
      ∏ i ∈ Finset.range p, ((A i + p - 1 - i).factorial : ℝ) := by exact_mod_cast hH
  have hΔ : ∀ i ∈ Finset.range p, ∀ l ∈ Finset.Ioo i p, (0 : ℝ) < ((A i + l - A l - i : ℕ) : ℝ) := by
    intro i _ l hl
    rw [Finset.mem_Ioo] at hl
    have ha : A l ≤ A i := apN_anti D L Del h0 h1 hj z hl.1 hl.2
    have : 1 ≤ A i + l - A l - i := by omega
    exact_mod_cast this
  have hΔp : (0 : ℝ) < ∏ i ∈ Finset.range p, ∏ l ∈ Finset.Ioo i p, ((A i + l - A l - i : ℕ) : ℝ) :=
    Finset.prod_pos fun i hi => Finset.prod_pos fun l hl => hΔ i hi l hl
  have hFp : (0 : ℝ) < ∏ i ∈ Finset.range p, ((A i + p - 1 - i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hHp : (Formalism.LatticeIndexTer.hookProd μ : ℝ) ≠ 0 := by
    intro h0'; rw [h0', zero_mul] at hR; linarith
  have hlog : Real.log (Formalism.LatticeIndexTer.hookProd μ : ℝ) =
      Real.log (∏ i ∈ Finset.range p, ((A i + p - 1 - i).factorial : ℝ)) -
        Real.log (∏ i ∈ Finset.range p, ∏ l ∈ Finset.Ioo i p, ((A i + l - A l - i : ℕ) : ℝ)) := by
    rw [← hR, Real.log_mul hHp hΔp.ne']; ring
  unfold NumDatum.logHook
  rw [hdiag, hlog, Real.log_prod (fun i _ => by positivity)]
  rw [Real.log_prod (fun i hi => (Finset.prod_pos fun l hl => hΔ i hi l hl).ne')]
  unfold DV.logHook
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < p := Finset.mem_range.1 hi
    rw [← apN_cast D L Del h0 h1 hj z hi']
    obtain ⟨k, hk⟩ : ∃ k, A i + p - 1 - i = k := ⟨_, rfl⟩
    have hk1 : k + 1 + i = A i + p := by omega
    have hk2 : ((A i : ℕ) : ℝ) + (p : ℝ) - (i : ℝ) = (k : ℝ) + 1 := by
      have : ((k + 1 + i : ℕ) : ℝ) = ((A i + p : ℕ) : ℝ) := by rw [hk1]
      push_cast at this; linarith
    rw [hk, hk2, Real.Gamma_nat_eq_factorial]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < p := Finset.mem_range.1 hi
    rw [Real.log_prod (fun l hl => (hΔ i hi l hl).ne')]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Ioo.1 hl
    rw [← apN_cast D L Del h0 h1 hj z hi', ← apN_cast D L Del h0 h1 hj z hl'.2]
    have ha : A l ≤ A i := apN_anti D L Del h0 h1 hj z hl'.1 hl'.2
    have e : ((A i + l - A l - i : ℕ) : ℝ) = (A i : ℝ) - (A l : ℝ) + (l : ℝ) - (i : ℝ) := by
      have h2 : A i + l - A l - i + A l + i = A i + l := by omega
      have : ((A i + l - A l - i + A l + i : ℕ) : ℝ) = ((A i + l : ℕ) : ℝ) := by rw [h2]
      push_cast at this; linarith
    rw [e]
end Formalism.L2.DIV.NumTieH
