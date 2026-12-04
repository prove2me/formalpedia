-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.diagonal_condition_of_split_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:34:02.389368+00:00
-- url     : https://prove2.me/submissions/eddf60c1-eee3-41a5-a3df-5f7a3f50fc4a

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (D : D7) (hstar : ∀ x : D.host.E, IsIntegral ℤ x → IsIntegral ℤ (star x))
    (cm : CMData D.host.F D.host.E) (T : ℕ) (hT : T.Prime) (pz : D.host.E) (hpzI : IsIntegral ℤ pz)
    (hpz : star pz * pz = (T : D.host.E))
    (hy : ∃ y : D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F,
      Formalism.UG.sigR cm.sig (FiniteAdeleRing (𝓞 D.host.F) D.host.F) y * y = -1) (lam : D.host.E) (hlamI : IsIntegral ℤ lam)
    (hlam : lam + star lam = 1) (h : D.sp = spL D.R hstar cm T hT pz hpz hy lam hlam) : IsG2 D :=
  ⟨hstar, cm, T, hT, pz, hpzI, hpz, hy, lam, hlamI, hlam, h⟩
end Formalism.IndefR.Seed.FrmC
