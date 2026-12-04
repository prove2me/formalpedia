-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.adapted_vectors_exist_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:40:27.047857+00:00
-- url     : https://prove2.me/submissions/33f2078e-8170-4e98-b2ae-8efb1ad457d5

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_c0.hex_05.Thm_Formalism_IndefR_Seed_FrmC_adapted_vectors_exist_iff
import Theorems.hex_31.hex_95.Thm_Formalism_IndefR_Seed_FrmC_adapted_vector_pairing_formula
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
theorem _root_.solution (D : D7) (h : IsG2 D) : Seed.Frm.AdaptedVectorsExist D := by
  obtain ⟨hstar, cm, T, hT, pz, _, hpz, hy, lam, _, hlam, hsp⟩ := h
  rw [adapted_vectors_exist_iff, hsp]
  exact ⟨fun j i => rawE _ (D.R.N j) (D.R.m - 1 - j) i, fun j i => rawEv _ (D.R.N j) (D.R.m - 1 - j) lam i,
    fun j => rawZ _ (D.R.N j) (D.R.m - 1 - j) pz, fun j _ hjm => adapted_vector_pairing_formula D.R pz T hpz lam hlam j hjm⟩
end Formalism.IndefR.Seed.FrmC
