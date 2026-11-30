-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.thetaR_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:31.548947+00:00
-- url     : https://prove2.me/submissions/ded52ab5-a0c9-4459-b15e-4c40b486099b

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB
namespace PositivityTheory.Rg.BcB
theorem _root_.solution {A : Type} [CommRing A] (σ : A →+* A) (n : ℕ) (g : GL (Fin n) A) :
    (thetaR σ n g).val = (((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A).map σ)ᵀ := rfl
end PositivityTheory.Rg.BcB
