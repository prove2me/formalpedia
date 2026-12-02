-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_productReadout_mass
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:47:02.067411+00:00
-- url     : https://prove2.me/submissions/a9d5c04c-28da-4b70-9a6f-f812c99da4e0

import Theorems.hex_14.hex_d3.Thm_GL2QFT_Circuits_shorDlog_frequencyMass
import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL


-- Summation over an injectively encoded set of basis strings. The image
-- argument follows the accepted clean-recovery error proof; an arbitrary event can depend on the physical output word.
private lemma packed_sum {T R : Type} [Fintype T] [Fintype R]
    (e : T ↪ R) (v : EuclideanSpace ℂ T) (E : R → Prop) [DecidablePred E] :
    (∑ r : R, if E r then ‖push e v r‖^2 else 0) =
      ∑ t : T, if E (e t) then ‖v t‖^2 else 0 := by
  classical
  have inside (t : T) : push e v (e t) = v t := by simp [push,e.injective.eq_iff]
  have outside (r : R) (hr : r ∉ Finset.univ.image e) : push e v r = 0 := by
    have hn (t : T) : e t ≠ r := fun h => hr (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,h⟩)
    simp [push,hn]
  calc
    _ = ∑ r ∈ Finset.univ.image e, if E r then ‖push e v r‖^2 else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      simp [outside r hr]
    _ = ∑ t : T, if E (e t) then ‖push e v (e t)‖^2 else 0 :=
      Finset.sum_image (fun _ _ _ _ h => e.injective h)
    _ = _ := by simp only [inside]

theorem solution
    {N M W w : ℕ} [NeZero N] (d : ZMod N)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (hw : W ≤ w)
    (pack : Outcomes N M ↪ Qubits w)
    (hpack : ∀ p, readOut hw (pack p) = word W (decode N W (transcript p.1 p.2.1))) :
    let z := push pack (productState (M := M) (trialAmp d))
    ‖z‖ = 1 ∧ ∀ answer, badMass (readOut hw) answer z = idealBad M W d decode answer := by
  classical
  let s := productState (M := M) (trialAmp d)
  let z := push pack s
  change ‖z‖ = 1 ∧ _
  have byLabel (u v : Fin M → ZMod N) :
      ∑ t : Fin M → ZMod N, ‖s (u,v,t)‖^2 = ∏ i, frequencyMass d (u i) (v i) := by
    simp only [s,productState,WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun i (t : ZMod N) => ‖trialAmp d (u i) (v i) t‖^2)).symm
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have sumV (u : Fin M → ZMod N) :
      ∑ v : Fin M → ZMod N, ∏ i, frequencyMass d (u i) (v i) = ((N : ℝ)⁻¹)^M := by
    rw [← Fintype.prod_sum]
    simp [shorDlog_frequencyMass]
  have massTotal : ∑ p : Outcomes N M, ‖s p‖^2 = 1 := by
    simp only [Fintype.sum_prod_type, byLabel, sumV]
    simp [Fintype.card_pi, ZMod.card]
  constructor
  · have hh := packed_sum pack s (fun _ => True)
    simp only [ite_true] at hh
    have hz : ‖z‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hh.trans massTotal
    nlinarith [norm_nonneg z]
  · intro answer
    unfold badMass
    have hh := packed_sum pack s (fun q => readOut hw q ≠ answer)
    simp only [ne_eq, ite_not] at hh
    trans ∑ p : Outcomes N M, if readOut hw (pack p) = answer then 0 else ‖s p‖^2
    · convert! hh using 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
        split_ifs <;> rfl
    simp only [Fintype.sum_prod_type, hpack, idealBad]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : word W (decode N W (transcript u v)) = answer
    · simp [h]
    · simpa only [h, if_false] using byLabel u v
