-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.map_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:25:56.684475+00:00
-- url     : https://prove2.me/submissions/01e657eb-ed0d-4bbf-ae96-99e441343009

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
private theorem portHelpera0755a84a7e8 (D : Subobject E) (a b : Subobject (D : X.Modules)) :
    (Subobject.map D.arrow).obj (a ⊔ b) =
      (Subobject.map D.arrow).obj a ⊔ (Subobject.map D.arrow).obj b := (Subobject.mapPullbackAdj D.arrow).gc.l_sup
end
end GlobalTheory.CompanionTheory.GE.Comb
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}

theorem solution (D : Subobject E) (c e : ℕ) :
    (Subobject.map D.arrow).obj (restrictSys I D S c e) =
      (D ⊓ S (e + c)) ⊔ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) := by
  rw [restrictSys, GlobalTheory.CompanionTheory.GE.Comb.portHelpera0755a84a7e8, Subobject.inf_eq_map_pullback]
