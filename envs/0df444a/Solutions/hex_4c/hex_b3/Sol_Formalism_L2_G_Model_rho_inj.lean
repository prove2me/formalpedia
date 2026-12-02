-- Prove2me | solution 1 for Formalism.L2.G.Model.rho_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:12.271346+00:00
-- url     : https://prove2.me/submissions/6065c5dd-3e07-422c-9ec7-a5bd13defee2

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_31.hex_3c.Thm_Formalism_L2_G_Model_intl_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution {k : ℕ} (μ : Fin (k + 1) → ℤ) : Function.Injective (rho μ) := by
  intro f g h
  have hr : restr f.1 = restr g.1 := congrArg Subtype.val h
  have hcol : ∀ t : Fin (k + 1), ∀ a : Fin k, f.1 a.castSucc t = g.1 a.castSucc t := by
    intro t a
    induction t using Fin.lastCases with
    | last =>
      rw [intl_zero f.1 f.2.1 k (Fin.last k) rfl a.castSucc (by rw [Fin.coe_castSucc]; exact a.isLt),
        intl_zero g.1 g.2.1 k (Fin.last k) rfl a.castSucc (by rw [Fin.coe_castSucc]; exact a.isLt)]
    | cast t => exact congrFun (congrFun hr a) t
  apply Subtype.ext
  funext a t
  induction a using Fin.lastCases with
  | cast a => exact hcol t a
  | last =>
    have e1 := f.2.2 t
    have e2 := g.2.2 t
    rw [Fin.sum_univ_castSucc] at e1 e2
    have hs : (∑ a : Fin k, f.1 a.castSucc t) = ∑ a : Fin k, g.1 a.castSucc t :=
      Finset.sum_congr rfl (fun a _ => hcol t a)
    rw [hs] at e1
    have h4 : (∑ a : Fin k, g.1 a.castSucc t) + f.1 (Fin.last k) t =
        (∑ a : Fin k, g.1 a.castSucc t) + g.1 (Fin.last k) t := by exact_mod_cast e1.trans e2.symm
    omega
end Formalism.L2.G.Model
