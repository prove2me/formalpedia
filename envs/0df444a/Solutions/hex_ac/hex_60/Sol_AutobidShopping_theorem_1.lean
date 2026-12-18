-- Prove2me | solution 1 for AutobidShopping.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:35:09.605089+00:00
-- url     : https://prove2.me/submissions/a4ee3722-9e35-4586-b3bd-5b1a9d8e9041
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_0e.hex_41.Thm_AutobidShopping_theorem_2
import Theorems.hex_69.hex_20.Thm_AutobidShopping_lemma_1
import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

open AutobidShopping Filter Topology
theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (hA : 1 ≤ A) (M : Mechanism) :
    ∃ (α : Fin n → ℝ) (π : Alloc n m → ℝ), IsAutobidEq v c A M α π := by
  classical
  let e : ℕ → ℝ := fun t => 1 / (t + 1 : ℝ)
  have he (t) : 0 < e t := by dsimp [e]; positivity
  choose α hα using fun t => theorem_2 v c hI A hA M (e t) (he t)
  let p := fun t => inducedLaw v (e t) (α t)
  have hp (t) (a : Alloc n m) : p t a ∈ Set.Icc 0 1 := by
    dsimp [p, inducedLaw]
    have box : noiseBox n m (e t) = Set.Icc (fun _ => (0 : ℝ)) (fun _ => e t) :=
      Set.pi_univ_Icc _ _
    have vol : MeasureTheory.volume.real (noiseBox n m (e t)) = e t ^ (n*m) := by
      rw [box, MeasureTheory.measureReal_def, Real.volume_Icc_pi_toReal (fun _ => (he t).le)]
      simp [Item]
    constructor
    · positivity
    · rw [← div_eq_inv_mul, div_le_one (pow_pos (he t) _), ← vol]
      refine MeasureTheory.measureReal_mono Set.inter_subset_left ?_
      rw [box]
      exact isCompact_Icc.measure_ne_top
  let s := Set.Icc (fun _ : Fin n => (1:ℝ)) (fun _ => A)
  let u := Set.Icc (fun _ : Alloc n m => (0:ℝ)) (fun _ => 1)
  have mem (t) : (α t,p t) ∈ s ×ˢ u :=
    ⟨⟨fun i => ((hα t).1 i).1,fun i => ((hα t).1 i).2⟩,
     ⟨fun a => (hp t a).1,fun a => (hp t a).2⟩⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq mem
  refine ⟨z.1,z.2,lemma_1 v c hI A M (e ∘ φ) (fun t => he _) ?_ (α ∘ φ)
    (fun t => hα _) _ hz.fst_nhds _ ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  · exact fun a => (tendsto_pi_nhds.mp hz.snd_nhds) a
