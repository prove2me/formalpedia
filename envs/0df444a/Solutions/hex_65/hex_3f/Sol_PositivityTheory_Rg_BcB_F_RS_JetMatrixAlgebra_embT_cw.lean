-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra.embT_cw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:00.24602+00:00
-- url     : https://prove2.me/submissions/48b2dc26-d1ea-4272-87cb-047b31f1358c

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_00.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNormalisedOfDualIsConj
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_81.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_SaturationTransportPair
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_59.hex_0a.Thm_GlobalTheory_ThetaSatake_thetaGL_conj
import Theorems.hex_ad.hex_1d.Thm_GlobalTheory_ThetaSatake_theta_locGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open GlobalTheory.LFun.ConjPlace (dGL apply_heckeVec_shift Tj_shift_self satEig_inv_mul satEig_zero Tj_invT map_mem_Ov_iff
  mem_iff_invT dGL_comm)
open PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra
open GlobalTheory.ThetaSatake
variable (x : Pl E) (n : ℕ)
namespace PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra
theorem _root_.solution (g : GLw n (cw x)) :
    embT n (cw x) g = embW n x (PhiU n (x.adicCompletion E) *
      GlobalTheory.LFun.ConjPlace.invT (cloc x) n g * (PhiU n (x.adicCompletion E))⁻¹) := by
  have h := GlobalTheory.ThetaPull.thetaA_finGL (E := E) (a := n) (locGL E n (cw x) g)
  rw [theta_locGL, thetaGL_conj] at h
  exact h
end PositivityTheory.Rg.BcB.F.RS.JetMatrixAlgebra
