-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.qc_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:52.71311+00:00
-- url     : https://prove2.me/submissions/ffeb8852-b2c6-48ff-be31-ab2e87c3ccac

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
import Theorems.hex_80.hex_38.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pullback
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pow
import Theorems.hex_df.hex_14.Thm_GlobalTheory_CompanionTheory_GE_supsecs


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
variable {D : Subobject E}
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D) (c e : ℕ) :
    QC (restrictSys I D S c e) :=
  (GlobalTheory.CompanionTheory.GE.supsecs hD _ _ (qc_pullback hE hD (hS.qcoh _)) (qc_pow I hD _)).1
end GlobalTheory.CompanionTheory.GE.Comb
