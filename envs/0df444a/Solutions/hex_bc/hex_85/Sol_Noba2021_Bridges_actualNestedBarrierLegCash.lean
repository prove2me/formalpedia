-- Prove2me | solution 1 for Noba2021.Bridges.actualNestedBarrierLegCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:38:43.174421+00:00
-- url     : https://prove2.me/submissions/0ed69820-af0e-4903-ad25-3961ccaad8e4

import Theorems.hex_93.hex_3d.Thm_Noba2021_Bridges_stieltjesRestartCanonical
import Theorems.hex_7b.hex_ef.Thm_Noba2021_Bridges_nestedOneSidedLegCash
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ → ℝ) (a ε s T g : ℝ) (hs : 0 ≤ s)
    (hY : PathHyp Y a) (hZ : PathHyp Z (a+ε)) (hg : g ∈ Icc 0 ε)
    (L R U V : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (h2 : ∀ t, Z t-U t+V t ∈ Icc 0 (a+ε))
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hU : U.measure {t | Z t-U t+V t < a+ε} = 0)
    (hV : V.measure {t | 0 < Z t-U t+V t} = 0)
    (hshift : ∀ t ≥ s, Z t+(-U s+V s) = Y t+(-L s+R s)+g) :
    let y (t : ℝ) := Y (max s t)+(-L s+R s)
    let u (t : ℝ) := rsup (fun z => y z-a) t
    let r (t : ℝ) := rsup (fun z => -y z) t
    (∀ t ≤ T, BddAbove ((fun z => y z-a) '' Iic t)) →
    (∀ t ≤ T, BddAbove ((fun z => -y z) '' Iic t)) →
    ((∀ t ≤ T, y t+max 0 (r t) ≤ a) → ∀ t ∈ Icc s T,
      (L t-L s)-(U t-U s)=0 ∧
        (R t-R s)-(V t-V s)=max 0 (r t)-max 0 (r t-g)) ∧
    ((∀ t ≤ T, 0 ≤ y t-max 0 (u t)) → ∀ t ∈ Icc s T,
      (R t-R s)-(V t-V s)=0 ∧
        (L t-L s)-(U t-U s)=max 0 (u t)-max 0 (u t-(ε-g))) := by
  dsimp only
  let y (t : ℝ) := Y (max s t)+(-L s+R s)
  intro hB₁ hB₂
  have hz : (fun t => Z (max s t)+(-U s+V s)) = fun t => y t+g :=
    funext (fun t => hshift (max s t) (le_max_left _ _))
  have hA := Noba2021.Bridges.stieltjesRestartCanonical Y s a hs hY L R h1 hL hR
  have hB := Noba2021.Bridges.stieltjesRestartCanonical Z s (a+ε) hs hZ U V h2 hU hV
  dsimp only at hA hB
  have hC (t : ℝ) (ht : s ≤ t) := hB t ht
  have H := Noba2021.Bridges.nestedOneSidedLegCash y a T ε g hg.1 hg.2 hB₁ hB₂
  constructor
  · intro hn t ht
    obtain ⟨hL',hU',hR',hV'⟩ := H.1 hn t ht.2
    rw [(hA t ht.1).1,(hA t ht.1).2,(hC t ht.1).1,(hC t ht.1).2,hz]
    change Lst y a t-Lst (fun t => y t+g) (a+ε) t=0 ∧ _
    rw [hL',hU',hR',hV',sub_zero]
    exact ⟨rfl,rfl⟩
  · intro hn t ht
    obtain ⟨hR',hV',hL',hU'⟩ := H.2 hn t ht.2
    rw [(hA t ht.1).1,(hA t ht.1).2,(hC t ht.1).1,(hC t ht.1).2,hz]
    change Rst y a t-Rst (fun t => y t+g) (a+ε) t=0 ∧ _
    rw [hR',hV',hL',hU',sub_zero]
    exact ⟨rfl,rfl⟩
