-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.isOpen_posW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:21:28.271639+00:00
-- url     : https://prove2.me/submissions/f505ce40-4138-4528-adc4-e9703c0b2df4

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Theorems.hex_39.hex_3d.Thm_PositivityTheory_KB_WhittakerCocycle_posDef_of_sphere

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {L : Type} [Field L] [NumberField L] {N : ℕ} (w : InfinitePlace L) :
    IsOpen {h : HS L N | (mat h w).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro h0 h0p
  have hm : Continuous fun z : HS L N × (Fin N → ℂ) => mat z.1 w := by
    show Continuous fun z : HS L N × (Fin N → ℂ) => (z.1.1 w : Matrix (Fin N) (Fin N) ℂ)
    exact (continuous_apply w).comp (continuous_subtype_val.comp continuous_fst)
  have hg : Continuous fun z : HS L N × (Fin N → ℂ) => (star z.2 ⬝ᵥ (mat z.1 w *ᵥ z.2)).re :=
    Complex.continuous_re.comp ((continuous_snd.star).dotProduct (hm.matrix_mulVec continuous_snd))
  have hK : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := h0)
    (P := fun h v => 0 < (star v ⬝ᵥ (mat h w *ᵥ v)).re) (fun v hv => by
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      have hpos : 0 < (star v ⬝ᵥ (mat h0 w *ᵥ v)).re := by
        have := (show (mat h0 w).PosDef from h0p).re_dotProduct_pos hv0
        simpa using this
      exact (isOpen_lt continuous_const hg).mem_nhds hpos)
  filter_upwards [hev] with h hh
  exact posDef_of_sphere (mat_herm h w) fun v hv => hh v (by simpa using hv)
end PositivityTheory.KB.WhittakerCocycle
