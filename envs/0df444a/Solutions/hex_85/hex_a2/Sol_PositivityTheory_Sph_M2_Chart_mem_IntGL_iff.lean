-- Prove2me | solution 1 for PositivityTheory.Sph.M2.Chart.mem_IntGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:04:13.12111+00:00
-- url     : https://prove2.me/submissions/dc34679f-831d-4406-8f72-043f056a338c

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {c : L →+* L} {m : ℕ}
namespace PositivityTheory.Sph.M2.Chart
theorem _root_.solution {g : GL (Fin m ⊕ Fin m) L} :
    g ∈ IntGL L m ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v ((g⁻¹).val i j) ≤ 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨fun i j => (k.val i j).2, fun i j => ((k⁻¹).val i j).2⟩
  · rintro ⟨h1, h2⟩
    have inj : Function.Injective
        ((intL L).subtype.mapMatrix : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (intL L) →+* _) := fun a b e => by
      ext i j
      exact congrFun (congrFun e i) j
    refine ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · rw [map_mul, map_one]; exact Units.mul_inv g
    · rw [map_mul, map_one]; exact Units.inv_mul g
end PositivityTheory.Sph.M2.Chart
