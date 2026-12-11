-- Prove2me | solution 1 for P2M_GlobalTheory_TopFrameQ_abelian__of_basis_8ef46589d443
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:48:41.457379+00:00
-- url     : https://prove2.me/submissions/4eaa0e65-e2bb-49da-9142-babc0acc16a3

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_fc.hex_49.Thm_GlobalTheory_TopLaw_intAt_form_of_mem_stdAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopStep GlobalTheory.TopLaw
open GlobalTheory GlobalTheory.TopFrameQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopFrameQ
namespace abelian₂
theorem _root_.solution {n n' M : ℕ} (y : HomE E n' n) (hy : ∀ j, abelian₂ P n M (y (Pi.single j 1)))
    {v : Sp E n'} (hv : v ∈ stdAt E n' P) : abelian₂ P n M (y v) := by
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · exact intAt_form_of_mem_stdAt ((qOf P : E) ^ M) (LinearMap.proj l ∘ₗ y) (fun i => (hy i).1 l) hv
  · have := intAt_form_of_mem_stdAt (1 : E) (LinearMap.proj l ∘ₗ y)
      (fun i => by rw [one_mul]; exact (hy i).2 l hl) hv
    rw [one_mul] at this
    exact this
end abelian₂
end GlobalTheory.TopFrameQ
