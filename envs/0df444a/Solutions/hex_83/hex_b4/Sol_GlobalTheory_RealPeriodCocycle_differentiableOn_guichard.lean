-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.differentiableOn_guichard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:15.599168+00:00
-- url     : https://prove2.me/submissions/6c64ced6-9421-4455-8a1e-5c324c4c9c75

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_RealPeriodCocycle_differentiable_hurwitz
import Theorems.hex_84.hex_28.Thm_GlobalTheory_RealPeriodCocycle_norm_term_le
import Theorems.hex_22.hex_33.Thm_GlobalTheory_SCV_differentiableOn_iteratedFDeriv
import Theorems.hex_05.hex_5e.Thm_GlobalTheory_SCV_differentiableOn_tsum_of_normal_on_compacts
import Theorems.hex_23.hex_4d.Thm_GlobalTheory_SCV_iteratedDeriv_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {X : Set V} (hX : IsOpen X) {F : V × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (X ×ˢ Set.univ)) {l : V → ℂ} (hl : Differentiable ℂ l) :
    DifferentiableOn ℂ (fun x => guichard (fun ζ => F (x, ζ)) (l x)) X := by
  have hO : IsOpen (X ×ˢ (Set.univ : Set ℂ)) := hX.prod isOpen_univ
  have hent : ∀ x ∈ X, Differentiable ℂ fun ζ => F (x, ζ) := fun x hx ζ =>
    (hF.differentiableAt (hO.mem_nhds ⟨hx, trivial⟩)).comp ζ (by fun_prop)
  refine (GlobalTheory.SCV.differentiableOn_tsum_of_normal_on_compacts
    (F := fun n x => iteratedDeriv n (fun ζ => F (x, ζ)) 0 * hurwitz n (l x)) hX ?_ ?_).1
  · intro n
    refine DifferentiableOn.mul ?_ ((differentiable_hurwitz n).comp hl).differentiableOn
    have h1 : DifferentiableOn ℂ (fun x : V => iteratedFDeriv ℂ n F (x, 0)) X :=
      (GlobalTheory.SCV.differentiableOn_iteratedFDeriv hO hF n).comp (f := fun x : V => (x, (0 : ℂ)))
        (by fun_prop) fun x hx => ⟨hx, trivial⟩
    have h2 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => V × ℂ) ℂ
      (fun _ => ((0 : V), (1 : ℂ)))).differentiable.comp_differentiableOn h1
    refine h2.congr fun x hx => ?_
    have h3 := GlobalTheory.SCV.iteratedDeriv_line hO hF (c := (x, 0)) ⟨hx, trivial⟩ ((0 : V), (1 : ℂ)) n
    simpa using h3
  · intro K hK hKc
    obtain ⟨S, hS⟩ := hKc.exists_bound_of_continuousOn hl.continuous.continuousOn
    obtain ⟨C, hC⟩ := (hKc.prod (isCompact_sphere (0 : ℂ)
      (2 * Real.exp (2 * π * S)))).exists_bound_of_continuousOn
      (hF.continuousOn.mono (Set.prod_mono hK (Set.subset_univ _)))
    exact ⟨_, summable_geometric_two.mul_left _, fun n x hx =>
      norm_term_le (hent x (hK hx)) (fun ζ hζ => hC (x, ζ) ⟨hx, hζ⟩) n (hS x hx)⟩
end GlobalTheory.RealPeriodCocycle
