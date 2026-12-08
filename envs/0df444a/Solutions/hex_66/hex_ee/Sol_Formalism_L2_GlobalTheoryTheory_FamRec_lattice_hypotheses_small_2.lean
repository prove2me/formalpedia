-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.lattice_hypotheses_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:04:10.27431+00:00
-- url     : https://prove2.me/submissions/8d907622-e348-4798-aea7-2b56ffdf334d

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_a4.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_lattice_level_zero
import Theorems.hex_49.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lattice_N_prime_eq
import Theorems.hex_7b.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_RR
import Theorems.hex_55.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_all
import Theorems.hex_9e.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_del_famOf_rr
import Theorems.hex_5a.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card_rr
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq
import Theorems.hex_73.hex_61.Thm_Formalism_BasicNotions_D7_delpNonneg
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_ca.hex_a4.Thm_Formalism_HN_DualPolygon_dualLat_fg
import Theorems.hex_a5.hex_07.Thm_Formalism_HN_DualPolygon_dualLat_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : LatticeHypothesisOfColumnFacts := by
  intro D L m A sg hdef hRR hNu hrk hOne hht hDall hd1 hM hall hsg0 hsg20 hRs h0 h0' h1 he0 hse
  have hd0 : 0 ≤ D.what₂.delp := D.delpNonneg hDall
  obtain ⟨mY, mY', mblock, mγ, mBV, mV, mk1, mk2⟩ := hM
  have hN : (famOf L m A).N' = fun u => (D.div.Nu u).L := funext (lattice_N_prime_eq D L m A hdef)
  have hdel := del_famOf_rr L m A hDall
  have hD0 : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq D.u₀]; exact (D.mem D.u₀).A.Dstar_pos
  have hsum : 0 < ∑ u, Fintype.card (D.div.Nu u).ι :=
    Finset.sum_pos (fun u _ => by rw [← rank_eq_card_rr (D.div.Nu u) (hNu u).2]; exact hrk u) Finset.univ_nonempty
  have : FiniteDimensional D.what₂.LL D.div.RR.V := Module.Finite.of_basis D.div.RR.b
  unfold LChain2.Fam.LatHyp
  rw [hN, hdel]
  refine ⟨⟨Formalism.HN.DualPolygon.dualFrame_unit D.div.RR.X D.div_good.1, D.div_good.2, mY, mY',
    Formalism.HN.DualPolygon.dualLat_fg D.div.RR.L hRR.2, Formalism.HN.DualPolygon.dualLat_span D.div.RR.L hRR.1 hRR.2,
    fun u => (hNu u).1, fun u => (hNu u).2, hsum, hOne, hht, hd0, hd1, ?_, mblock⟩, mγ, mBV, mV, hD0, hsg0, hsg20, ?_,
    h0, h0', h1, he0, hse, ?_, ?_, ?_⟩
  · show (1 - D.what₂.delp) * (Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) : ℝ) ≤
      (Fintype.card D.div.RR.ι : ℝ)
    rw [card_all D hDall, card_RR, D.what₂.D_eq]
  · have hc : MatrixLatticeEstimates.RsG (famOf L m A).ιf = ∑ u, (D.duS u : ℝ) := by
      unfold MatrixLatticeEstimates.RsG
      refine Finset.sum_congr rfl (fun u _ => ?_)
      exact_mod_cast card_lattice_level_zero D u
    rw [hc]
    exact hRs
  · intro u u' huu
    have hc : ∀ u, (Fintype.card ((famOf L m A).ιf u) : ℝ) = (D.duS u : ℝ) := fun u => by
      exact_mod_cast card_lattice_level_zero D u
    rw [hc u, hc u']
    exact mk1 u u' huu
  · intro u
    have hc : (Fintype.card ((famOf L m A).ιf u) : ℝ) = (D.duS u : ℝ) := by
      exact_mod_cast card_lattice_level_zero D u
    rw [hc]
    exact mk2 u
  · show (Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) : ℝ) ≤ (1 + A.η1) * D.what₂.Dstar
    rw [card_all D hDall]
    exact hall
end Formalism.L2.GlobalTheoryTheory.FamRec
