-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.del_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:51.004544+00:00
-- url     : https://prove2.me/submissions/2d18cad7-8382-4dae-bd9e-3b70d77f2ed1

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_a9.hex_85.Thm_Formalism_BasicNotions_D7_Drows_le_Dall
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hD : 0 < D.what₂.Dall) : (famOf L m A).del = D.what₂.delp := by
  show 1 - (Fintype.card D.div.RR.ι : ℝ) / (Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) : ℝ) = _
  have hκ : Fintype.card D.div.RR.ι = D.what₂.Drows := by
    rw [← Module.finrank_eq_card_basis D.div.RR.b, D.RRV_finrank]
  have hle := D.Drows_le_Dall hD
  have hα : Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) = D.what₂.Dall := by
    rw [Fintype.card_sum, Fintype.card_fin, hκ]; omega
  rw [hα, hκ, D.what₂.D_eq]
  have : (0 : ℝ) < (D.what₂.Dall : ℝ) := by exact_mod_cast hD
  field_simp
  ring
end Formalism.L2.GlobalTheoryTheory.FamRec
