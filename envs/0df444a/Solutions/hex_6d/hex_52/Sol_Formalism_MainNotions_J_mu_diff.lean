-- Prove2me | solution 1 for Formalism.MainNotions.J.mu_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:30.653448+00:00
-- url     : https://prove2.me/submissions/dfe1393d-84ec-4c02-82ac-919250d53bad

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_16.hex_df.Thm_Formalism_MainNotions_J_mu_frac
import Theorems.hex_b4.hex_50.Thm_Formalism_MainNotions_J_Iu_ne_zero
import Theorems.hex_2b.hex_58.Thm_Formalism_MainNotions_J_log_absNorm_Iu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (L : SizeData₂ D) (hdef : DV.NprimeDef D L) (u : D.what₂.Word)
    (hX : ∀ v, IsUnit ((D.div.Nu u).X v).det)
    (hfg : (D.div.Nu u).L.FG) (hne : (D.div.Nu u).L ≠ ⊥) :
    (D.div.Nu u).mu - (L.NuH u).mu =
      ∑ w ∈ L.supp, 2 * SizeData₂.lwP w * (⌊DV.ur D w (L.sg u w)⌋ : ℝ) := by
  have h := mu_frac (D.div.Nu u).b (D.div.Nu u).X hX (DV.Iu D L u) (Iu_ne_zero D L u)
    (L.NuLat u) (D.div.Nu u).L (hdef u) hfg hne
  have h' : (D.div.Nu u).mu = (L.NuH u).mu -
      2 * Real.log ((FractionalIdeal.absNorm (DV.Iu D L u) : ℚ) : ℝ) / (finrank ℚ D.what₂.LL : ℝ) := h
  rw [h', log_absNorm_Iu]
  have : ∀ w ∈ L.supp, 2 * SizeData₂.lwP w * (⌊DV.ur D w (L.sg u w)⌋ : ℝ) =
      2 * ((⌊DV.ur D w (L.sg u w)⌋ : ℝ) * Real.log (Ideal.absNorm (D.plEq w).asIdeal : ℝ)) /
        (finrank ℚ D.what₂.LL : ℝ) := by
    intro w _
    unfold SizeData₂.lwP lw
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← Finset.mul_sum]
  ring
end Formalism.MainNotions.J
