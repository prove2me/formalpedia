-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.norm_three_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:42:03.885743+00:00
-- url     : https://prove2.me/submissions/7afa7588-c538-485c-851a-da35446757cc

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_7d.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_pos
import Theorems.hex_05.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_schurPlane_posDef
import Theorems.hex_ba.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_core
import Theorems.hex_d8.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_empty
import Theorems.hex_82.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_gram
import Theorems.hex_6e.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_re_mul_of_pos
import Theorems.hex_36.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_re_pos
import Theorems.hex_6f.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_log_gram
import Theorems.hex_25.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_sum_xi
import Theorems.hex_fc.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_steps
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_omIdx
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SchurCalc
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : ∀ (N j : ℕ) (a b ca cb : Fin N) (G h : Matrix (Fin N) (Fin N) ℂ), j ≤ N → (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsBlockDiag j G → G.PosDef → IsBlockDiag j h → h.det ≠ 0 → ∃ G₂ : Matrix (Fin 2) (Fin 2) ℂ, G₂.PosDef ∧ (∀ r s : Fin 2, G₂ r s = minorIJ (hᴴ * G * h) (insert (![ca, cb] r) ((stepCols N j a).erase ca)) (insert (![ca, cb] s) ((stepCols N j a).erase ca)) / minorIJ (hᴴ * G * h) ((stepCols N j a).erase ca) ((stepCols N j a).erase ca)) ∧ ∀ t : ℂ, (∑ i : Fin N, (xiCoef () a ((), i) : ℝ) * (blockPot j i G (h * (1 + Matrix.single cb ca t)) + if IsProperStep N j i then 0 else Real.log ‖if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1) else minorIJ h (omIdx N j) (omIdx N j)‖)) = xiPot G₂ t := by
  intro N j a b ca cb G h hj hb hcase hca hcb hG hGp hh hdet
  have ha2 := a.2
  have hb2 := b.2
  obtain ⟨lo, m1, m2, m3, m4, m5⟩ := steps hj hb hcase hca hcb
  obtain ⟨C, hCdef⟩ : ∃ C, C = (stepCols N j a).erase ca := ⟨_, rfl⟩
  rw [← hCdef]
  have hCm : ∀ c : Fin N, c ∈ C ↔ lo ≤ c ∧ (c : ℕ) < ca := fun c => by
    rw [hCdef, Finset.mem_erase, m1, Ne, Fin.ext_iff]
    omega
  have hSa : stepCols N j a = insert ca C := by
    rw [hCdef]
    exact (Finset.insert_erase ((m1 ca).2 ⟨m5, le_rfl⟩)).symm
  have hSb : stepCols N j b = insert cb (insert ca C) := by
    ext c
    rw [m2, Finset.mem_insert, Finset.mem_insert, hCm, Fin.ext_iff, Fin.ext_iff]
    omega
  have hC : ∀ c ∈ C, c < ca := fun c hc => Fin.lt_def.2 ((hCm c).1 hc).2
  have hab : ca < cb := Fin.lt_def.2 (by omega)
  obtain ⟨H, hHdef⟩ : ∃ H, H = hᴴ * G * h := ⟨_, rfl⟩
  rw [← hHdef]
  have hH : H.PosDef := by
    rw [hHdef]
    exact hGp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det h).2 hdet.isUnit))
  obtain ⟨e1, e2⟩ := core H hH C ca cb hC hab
  have hS := schurPlane_posDef hH C hC hab
  refine ⟨schurPlane H C ca cb, hS, e1, fun t => ?_⟩
  obtain ⟨f0, f1, f2⟩ := e2 t
  obtain ⟨-, -, z2⟩ := e2 0
  have hU : (h * (1 + Matrix.single cb ca t))ᴴ * G * (h * (1 + Matrix.single cb ca t)) =
      (1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t) := by
    rw [hHdef]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have z2' : minorIJ H (insert cb (insert ca C)) (insert cb (insert ca C)) = minorIJ H C C * (schurPlane H C ca cb).det := by
    simpa using z2
  have D0pos : 0 < minorIJ H C C := minor_pos hH C
  have hdS : 0 < (schurPlane H C ca cb).det := hS.det_pos
  have hherm : 0 < herm2 (schurPlane H C ca cb) ![1, t] ![1, t] :=
    hS.dotProduct_mulVec_pos (fun e => by simpa using congrFun e 0)
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ, g = if j ≤ (a : ℕ) then minorIJ G (wIdx N j) (wIdx N j) else 1 := ⟨_, rfl⟩
  have hmw : 0 < minorIJ G (wIdx N j) (wIdx N j) := minor_pos hGp _
  have hmo : 0 < minorIJ G (omIdx N j) (omIdx N j) := minor_pos hGp _
  have gpos : 0 < g := by
    rw [hgdef]
    split_ifs
    · exact hmw
    · exact one_pos
  have hdf : ∀ i : Fin N, (j ≤ (i : ℕ) + 1 ↔ j ≤ (a : ℕ)) → (i : ℕ) + 1 ≠ N → detFac j i G = g := fun i h1 h2 => by
    unfold detFac
    rw [if_neg h2, mul_one, hgdef]
    simp only [h1]
  let T : Fin N → ℝ := fun i => blockPot j i G (h * (1 + Matrix.single cb ca t)) + if IsProperStep N j i then 0 else
    Real.log ‖if (i : ℕ) + 1 = j then (if (a : ℕ) < j then minorIJ h (wIdx N j) (wIdx N j) else 1)
      else minorIJ h (omIdx N j) (omIdx N j)‖
  have hprop : ∀ i : Fin N, IsProperStep N j i → detFac j i G = g →
      T i = (1 / 2) * Real.log g.re + (1 / 2) * Real.log
        (minorIJ ((1 + Matrix.single cb ca t)ᴴ * H * (1 + Matrix.single cb ca t)) (stepCols N j i) (stepCols N j i)).re := by
    intro i hp hd
    show blockPot j i G (h * (1 + Matrix.single cb ca t)) + _ = _
    rw [if_pos hp, add_zero]
    unfold blockPot
    rw [if_pos hp, hd, hU]
  have Ta : T a = (1 / 2) * Real.log g.re + (1 / 2) * Real.log (minorIJ H C C * herm2 (schurPlane H C ca cb) ![1, t] ![1, t]).re := by
    have hp : IsProperStep N j a := ⟨by omega, by omega⟩
    rw [hprop a hp (hdf a (by omega) hp.2), hSa, f1]
  have Tb : T b = (1 / 2) * Real.log g.re + (1 / 2) * Real.log (minorIJ H C C * (schurPlane H C ca cb).det).re := by
    by_cases hp : IsProperStep N j b
    · rw [hprop b hp (hdf b (by have := hp.1; omega) hp.2), hSb, f2]
    · show blockPot j b G (h * (1 + Matrix.single cb ca t)) + _ = _
      rw [if_neg hp]
      unfold blockPot
      rw [if_neg hp, add_zero, ← z2', ← hSb]
      rcases hcase with hW | hO
      · have hbj : (b : ℕ) + 1 = j := by
          by_contra hne
          exact hp ⟨hne, by omega⟩
        have hSw : stepCols N j b = wIdx N j := by
          ext c
          have := c.2
          simp only [stepCols, wIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [if_pos (by omega)]
          omega
        have hg1 : g = 1 := by
          rw [hgdef, if_neg (by omega)]
        have hd : detFac j b G = minorIJ G (wIdx N j) (wIdx N j) := by
          unfold detFac
          rw [if_pos (by omega)]
          split_ifs with hbN
          · have : omIdx N j = ∅ := by
              ext c
              simp [omIdx]
              omega
            rw [this, minor_empty, mul_one]
          · rw [mul_one]
        have hq := minor_pos hH (wIdx N j)
        rw [hHdef, minor_gram (MinorCalc.support_wIdx hG) (MinorCalc.support_wIdx hh)] at hq
        rw [if_pos hbj, if_pos (by omega), hd, hSw, hHdef, minor_gram (MinorCalc.support_wIdx hG)
          (MinorCalc.support_wIdx hh), log_gram hmw hq, hg1]
        simp
      · have hbN : (b : ℕ) + 1 = N := by
          by_contra hne
          exact hp ⟨by omega, hne⟩
        have hSo : stepCols N j b = omIdx N j := by
          ext c
          have := c.2
          simp only [stepCols, omIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [if_neg (by omega)]
          omega
        have hg1 : g = minorIJ G (wIdx N j) (wIdx N j) := by
          rw [hgdef, if_pos hO]
        have hd : detFac j b G = minorIJ G (wIdx N j) (wIdx N j) * minorIJ G (omIdx N j) (omIdx N j) := by
          unfold detFac
          rw [if_pos (by omega), if_pos hbN]
        have hq := minor_pos hH (omIdx N j)
        rw [hHdef, minor_gram (MinorCalc.support_omIdx hG) (MinorCalc.support_omIdx hh)] at hq
        rw [if_neg (by omega), hd, hSo, hHdef, minor_gram (MinorCalc.support_omIdx hG)
          (MinorCalc.support_omIdx hh), hg1, re_mul_of_pos hmw, Real.log_mul (re_pos hmw).ne' (re_pos hmo).ne',
          ← log_gram hmo hq]
        ring
  have hz1 : (a : ℕ) = 0 ∨ (a : ℕ) = j → minorIJ H C C = 1 := fun hh' => by
    have : C = ∅ := by
      ext c
      rw [hCm]
      have := m4 hh'
      simp
      omega
    rw [this, minor_empty]
  refine (sum_xi T a b hb ((1 / 2) * Real.log g.re + (1 / 2) * Real.log (minorIJ H C C).re) ?_ ?_).trans ?_
  · intro i hi
    by_cases hp : IsProperStep N j i
    · have hC' : stepCols N j i = C := by
        ext c
        rw [m3 i hi hp.1, hCm]
      rw [hprop i hp (hdf i (by omega) hp.2), hC', f0]
    · have hij : (i : ℕ) + 1 = j := by
        by_contra hne
        exact hp ⟨hne, by omega⟩
      show blockPot j i G (h * (1 + Matrix.single cb ca t)) + _ = _
      rw [if_neg hp, if_pos hij, if_neg (by omega)]
      unfold blockPot
      rw [if_neg hp, hdf i (by omega) (by omega), hz1 (Or.inr (by omega))]
      simp
  · intro h0
    have hg1 : g = 1 := by
      rw [hgdef]
      split_ifs with hjo
      · have : wIdx N j = ∅ := by
          ext c
          have := c.2
          simp [wIdx]
          omega
        rw [this, minor_empty]
      · rfl
    rw [hg1, hz1 (Or.inl h0)]
    simp
  · rw [Ta, Tb, re_mul_of_pos D0pos, re_mul_of_pos D0pos, Real.log_mul (re_pos D0pos).ne' (re_pos hdS).ne',
      Real.log_mul (re_pos D0pos).ne' (re_pos hherm).ne']
    unfold xiPot
    ring
end GlobalTheory.CompanionTheory.Ar.PB
