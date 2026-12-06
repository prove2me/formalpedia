-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.mem_range_boxL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:50.244574+00:00
-- url     : https://prove2.me/submissions/5887e81a-3c15-4298-8c8e-9e72215991e6

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
theorem solution [T2Space A] [T2Space B] {f : A × B → ℂ} (hf : f ∈ SB (A × B)) : f ∈ LinearMap.range boxL := by
  classical
  have hK : IsCompact (tsupport f) := hf.2
  have z : ∀ x y, (x, y) ∉ tsupport f → f (x, y) = 0 := fun x y h => image_eq_zero_of_notMem_tsupport h
  have hl : IsLocallyConstant fun x y => f (x, y) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have h1 := (hK.image continuous_snd).eventually_forall_of_forall_eventually (x₀ := x)
      (P := fun x' y => f (x', y) = f (x, y)) fun y _ => by
        have a := (IsLocallyConstant.iff_eventually_eq _).1 hf.1 (x, y)
        have b : ∀ᶠ w : A × B in 𝓝 (x, y), f (x, w.2) = f (x, y) :=
          (IsLocallyConstant.iff_eventually_eq _).1 (hf.1.comp_continuous (f := fun w : A × B => (x, w.2)) (by fun_prop)) (x, y)
        filter_upwards [a, b] with w h h' using h.trans h'.symm
    filter_upwards [h1] with x' h
    funext y
    by_cases hy : y ∈ Prod.snd '' tsupport f
    · exact h y hy
    · rw [z _ _ fun h => hy ⟨_, h, rfl⟩, z _ _ fun h => hy ⟨_, h, rfl⟩]
  have hfin : ((fun x y => f (x, y)) '' (Prod.fst '' tsupport f)).Finite := by
    letI : TopologicalSpace (B → ℂ) := ⊥
    haveI : DiscreteTopology (B → ℂ) := ⟨rfl⟩
    exact ((hK.image continuous_fst).image hl.continuous).finite_of_discrete
  have e : f = ∑ g ∈ hfin.toFinset, fun w : A × B =>
      Set.indicator {x | (fun y => f (x, y)) = g} (fun x => if g = 0 then (0 : ℂ) else 1) w.1 * g w.2 := funext fun w => by
    rw [Finset.sum_apply, Finset.sum_eq_single (fun y => f (w.1, y)) (fun g _ hg => by simp [hg.symm])]
    · by_cases h : (fun y => f (w.1, y)) = 0
      · simpa [h] using congrFun h w.2
      · simp [h]
    · intro h
      exact mul_eq_zero_of_right _ (z w.1 w.2 fun h' => h (hfin.mem_toFinset.2 ⟨_, ⟨_, h', rfl⟩, rfl⟩))
  rw [e]
  refine Submodule.sum_mem _ fun g hg => ?_
  obtain ⟨x, -, rfl⟩ := hfin.mem_toFinset.1 hg
  refine ⟨(⟨_, (LocallyConstant.indicator (LocallyConstant.const A _) (hl.isClopen_fiber _)).2,
    HasCompactSupport.intro (hK.image continuous_fst) fun x' hx' => ?_⟩ : SB A) ⊗ₜ
    (⟨_, hf.1.comp_continuous (f := fun y => (x, y)) (by fun_prop),
      HasCompactSupport.intro (hK.image continuous_snd) fun y hy => z _ _ fun h => hy ⟨_, h, rfl⟩⟩ : SB B), rfl⟩
  have : (fun y => f (x', y)) = 0 := funext fun y => z _ _ fun h => hx' ⟨_, h, rfl⟩
  refine Set.indicator_apply_eq_zero.2 fun h => ?_
  exact if_pos (h.symm.trans this)
