-- Prove2me | solution 2 for GlobalTheory.ShFam.Hor.Mark.exists_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:13:15.108214+00:00
-- url     : https://prove2.me/submissions/7db75d0c-134a-4b59-83b3-6e5cbf7c1cef

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory.HolHom Filter
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.Mark
theorem _root_.solution {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ C) (g : B →+ C)
    (hf : Function.Injective f) (hg : Function.Injective g) (h : f.range = g.range) :
    ∃ T : A ≃+ B, ∀ a, g (T a) = f a := by
  refine ⟨(AddMonoidHom.ofInjective hf).trans ((AddEquiv.addSubgroupCongr h).trans
    (AddMonoidHom.ofInjective hg).symm), fun a => ?_⟩
  simp only [AddEquiv.trans_apply, AddMonoidHom.apply_ofInjective_symm]
  first | rfl | simp [AddMonoidHom.ofInjective_apply]
