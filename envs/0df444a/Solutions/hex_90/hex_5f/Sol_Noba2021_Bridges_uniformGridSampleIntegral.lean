-- Prove2me | solution 1 for Noba2021.Bridges.uniformGridSampleIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:40:36.63324+00:00
-- url     : https://prove2.me/submissions/f39f6226-403c-4231-83aa-b49c72f6878b

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem solution (T : ℝ) (hT : 0<T) (n : ℕ) (g : ℕ → ℝ) :
    let δ := T/((n:ℝ)+1)
    let k (s : ℝ) := ⌈s/δ⌉₊ - 1
    let G (s : ℝ) := g (k s)
    IntegrableOn G (Ioc 0 T) volume ∧
      (∫ s in Ioc (0:ℝ) T,G s)=δ*(∑ i ∈ Finset.range (n+1),g i) := by
  dsimp only
  let δ := T/((n:ℝ)+1)
  let k (s : ℝ) := ⌈s/δ⌉₊ - 1
  let G (s : ℝ) := g (k s)
  let Cell (i : ℕ) := Ioc ((i:ℝ)*δ) (((i:ℝ)+1)*δ)
  let S := Ioc (0:ℝ) T
  have hd : 0<δ := div_pos hT (by positivity)
  have hc (i : ℕ) (hi : i∈Finset.range (n+1)) : Cell i ⊆ S := by
    intro s hs
    have H : ((n:ℝ)+1)*δ=T := by
      unfold δ
      field_simp [show (n:ℝ)+1≠0 by positivity]
    have hn : (i:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (show i≤n by simpa using hi)
    exact ⟨(mul_nonneg (Nat.cast_nonneg i) hd.le).trans_lt hs.1,
      hs.2.trans ((mul_le_mul_of_nonneg_right hn hd.le).trans_eq H)⟩
  let E (s : ℝ) := ∑ i ∈ Finset.range (n+1), (Cell i).indicator (fun _ => g i) s
  have hOn : ∀ s∈S,G s=E s := by
    intro s hs
    obtain ⟨hk,hsk,hUnique⟩ := Noba2021.Bridges.uniformTimeGridCell T s hT hs n
    change k s<n+1 at hk
    change s∈Cell (k s) at hsk
    unfold E G
    rw [Finset.sum_eq_single (k s)]
    · exact (indicator_of_mem hsk (fun _ : ℝ => g (k s))).symm
    · intro i hi hne
      exact indicator_of_notMem (fun H => hne (hUnique i (Finset.mem_range.mp hi) H)) _
    · exact fun hn => False.elim (hn (Finset.mem_range.mpr hk))
  have hi (i : ℕ) : Integrable ((Cell i).indicator (fun _ => g i)) volume := by
    have hm : MeasurableSet (Cell i) := measurableSet_Ioc
    apply (integrable_indicator_iff hm).mpr
    refine integrableOn_const ?_ (by simp)
    change volume (Ioc ((i:ℝ)*δ) (((i:ℝ)+1)*δ))≠⊤
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hE : Integrable E volume := integrable_finset_sum _ (fun i _ => hi i)
  have hEq : G=ᵐ[volume.restrict S] E := (ae_restrict_mem measurableSet_Ioc).mono hOn
  refine ⟨hE.integrableOn.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  unfold E
  rw [integral_finset_sum _ (fun i _ => (hi i).integrableOn),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [integral_indicator (show MeasurableSet (Cell i) from measurableSet_Ioc),
    Measure.restrict_restrict (show MeasurableSet (Cell i) from measurableSet_Ioc),
    inter_eq_left.mpr (hc i hi'),integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
  change ((volume (Ioc ((i:ℝ)*δ) (((i:ℝ)+1)*δ))).toReal)*g i=δ*g i
  rw [Real.volume_Ioc,show ((i:ℝ)+1)*δ-(i:ℝ)*δ=δ by ring,ENNReal.toReal_ofReal hd.le]
