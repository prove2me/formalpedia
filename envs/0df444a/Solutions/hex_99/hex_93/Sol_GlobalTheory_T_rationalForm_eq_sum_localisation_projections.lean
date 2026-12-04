-- Prove2me | solution 1 for GlobalTheory.T.rationalForm_eq_sum_localisation_projections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:07:05.56882+00:00
-- url     : https://prove2.me/submissions/0bf47d99-a6c1-4010-aed0-60189e2d4110

import Mathlib
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjections
import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjectionsStatement
import Theorems.hex_e5.hex_22.Thm_GlobalTheory_NSideDecomp_iV_eq_sum_Psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (M : MtFam D) (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl), 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → HeckeStdTw T.B → ∀ y : D.what₂.MtL (D.what₂.muTw w) j, T.B.iV j w y = ∑ i ∈ (D.nd.locs j w).attach, T.Psi j w i.1 i.2 (D.nd.prMt i.1 (castMtInv D i.2 y)) := by
  first | exact @GlobalTheory.NSideDecomp.iV_eq_sum_Psi | exact GlobalTheory.NSideDecomp.iV_eq_sum_Psi | (intros; apply GlobalTheory.NSideDecomp.iV_eq_sum_Psi <;> assumption)
end _root_.GlobalTheory.T
