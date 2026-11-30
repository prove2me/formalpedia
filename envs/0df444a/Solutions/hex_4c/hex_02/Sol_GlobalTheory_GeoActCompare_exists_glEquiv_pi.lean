-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.exists_glEquiv_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:26:58.646782+00:00
-- url     : https://prove2.me/submissions/9f972db6-1414-4fc9-8d11-779c3346f3b9

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeoActCompare
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {R ι : Type} [CommRing R] {k : ι → Type} [∀ i, CommRing (k i)] (c : R ≃+* ∀ i, k i)
    (r : ℕ) :
    ∃ θ : (∀ i, GL (Fin r) (k i)) ≃* GL (Fin r) R, ∀ g i a b, c ((θ g).1 a b) i = (g i).1 a b := by
  let m : Matrix (Fin r) (Fin r) R ≃+* ∀ i, Matrix (Fin r) (Fin r) (k i) :=
    c.mapMatrix.trans Matrix.piRingEquiv
  refine ⟨MulEquiv.piUnits.symm.trans (Units.mapEquiv m.toMulEquiv).symm, fun g i a b => ?_⟩
  show m (m.symm (fun j => (g j).1)) i a b = _
  rw [m.apply_symm_apply]
end GlobalTheory.GeoActCompare
