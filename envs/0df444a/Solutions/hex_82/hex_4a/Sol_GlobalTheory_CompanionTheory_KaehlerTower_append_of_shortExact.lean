-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KaehlerTower.append_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:10.893935+00:00
-- url     : https://prove2.me/submissions/696be9a8-8a34-448c-b8e7-07ef7be3128b

import Mathlib
import Definitions.hex_4d.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KaehlerTower
namespace GlobalTheory.CompanionTheory.KaehlerTower
theorem _root_.solution {A M₁ M₂ M₃ : Type*} [CommRing A]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module A M₁] [Module A M₂] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) (hf : Function.Injective f)
    (hfg : Function.Exact f g) {e m : ℕ} (u : Fin e → M₁) (w : Fin m → M₂)
    (hu : LinearIndependent A u) (hus : Submodule.span A (Set.range u) = ⊤)
    (hw : LinearIndependent A (fun i => g (w i)))
    (hws : Submodule.span A (Set.range fun i => g (w i)) = ⊤) :
    LinearIndependent A (Fin.append (fun i => f (u i)) w) ∧
      Submodule.span A (Set.range (Fin.append (fun i => f (u i)) w)) = ⊤ := by
  have happ : Fin.append (fun i => f (u i)) w =
      Sum.elim (fun i => f (u i)) w ∘ finSumFinEquiv.symm := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp
  have hfu : LinearIndependent A (fun i => f (u i)) :=
    hu.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hw' : LinearIndependent A w := LinearIndependent.of_comp g hw
  have hcomp : ∀ y, g (f y) = 0 := fun y => (hfg (f y)).mpr ⟨y, rfl⟩
  have hdisj : Disjoint (Submodule.span A (Set.range fun i => f (u i)))
      (Submodule.span A (Set.range w)) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hgx : g x = 0 := by
      have hle : Submodule.span A (Set.range fun i => f (u i)) ≤ LinearMap.ker g := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hcomp _
      exact hle hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx'
    have h0 : ∑ i, c i • g (w i) = 0 := by simpa [map_sum] using hgx
    have hc := (Fintype.linearIndependent_iff.mp hw) c h0
    simp [hc]
  constructor
  · rw [happ]
    exact (hfu.sum_type hw' hdisj).comp _ finSumFinEquiv.symm.injective
  · rw [happ, Set.range_comp, finSumFinEquiv.symm.surjective.range_eq, Set.image_univ,
      Set.Sum.elim_range, Submodule.span_union, eq_top_iff]
    intro x _
    have hgx : g x ∈ Submodule.span A (Set.range fun i => g (w i)) := hws ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hgx
    have hker : g (x - ∑ i, c i • w i) = 0 := by
      simp [map_sum, hc]
    obtain ⟨y, hy⟩ := (hfg _).mp hker
    have hy' : y ∈ Submodule.span A (Set.range u) := hus ▸ Submodule.mem_top
    have hfy : f y ∈ Submodule.span A (Set.range fun i => f (u i)) := by
      have := Submodule.mem_map_of_mem (f := f) hy'
      rwa [Submodule.map_span, ← Set.range_comp] at this
    have hsum : ∑ i, c i • w i ∈ Submodule.span A (Set.range w) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hx : x = f y + ∑ i, c i • w i := by rw [hy]; abel
    rw [hx]
    exact Submodule.add_mem_sup hfy hsum
end GlobalTheory.CompanionTheory.KaehlerTower
