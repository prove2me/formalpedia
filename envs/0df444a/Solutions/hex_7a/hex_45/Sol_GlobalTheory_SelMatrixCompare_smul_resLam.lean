-- Prove2me | solution 1 for GlobalTheory.SelMatrixCompare.smul_resLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:47:31.578118+00:00
-- url     : https://prove2.me/submissions/128a1d20-098b-4e58-9c3e-f03a1644d52b

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
open GlobalTheory GlobalTheory.SelMatrixCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.SelMatrixCompare
theorem _root_.solution (i : X.Tw) (M : ℕ) (ι : Type) (x : abelian₂ X i M ι) (hx : x ∈ maxLam X i M ι) (b : ResLam X i M ι) :
    x • b = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (maxLam X i M ι) b
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right y _ hx)
end GlobalTheory.SelMatrixCompare
