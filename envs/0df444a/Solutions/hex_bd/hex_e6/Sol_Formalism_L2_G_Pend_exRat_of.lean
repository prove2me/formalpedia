-- Prove2me | solution 1 for Formalism.L2.G.Pend.exRat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:47.608294+00:00
-- url     : https://prove2.me/submissions/d3c7e161-423b-4d86-8fec-4c0ea4110090

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_2f.hex_ae.Thm_Formalism_L2_G_Pend_coefWf_iff
import Theorems.hex_70.hex_d1.Thm_Formalism_L2_G_Pend_coeff_one_l
import Theorems.hex_d7.hex_a7.Thm_Formalism_L2_G_Pend_cc_map
import Theorems.hex_ea.hex_ff.Thm_Formalism_L2_G_Pend_l_mem_ratSub
import Theorems.hex_be.hex_9d.Thm_Formalism_L2_G_Pend_ex_l
import Theorems.hex_e5.hex_02.Thm_Formalism_MainNotions_J_cc_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (g : G1 p) (hOk : g.Ok) (hM : ModelOverW g.lam g.abelian₂ g.C) : ExRat g := by
  have hex := hOk.2.2.1
  have hinv := hOk.2.2.2
  obtain ⟨l0, hl0⟩ := l_mem_ratSub g hOk.2.1 hM
  have hl00 : PowerSeries.constantCoeff l0 = 0 := by
    apply (k0ToC p).injective
    rw [map_zero, ← cc_map]
    exact (congrArg PowerSeries.constantCoeff hl0).trans (cc_l g)
  have hl01 : IsUnit (PowerSeries.coeff 1 l0) := by
    apply IsUnit.mk0
    intro h0
    have h1 := coeff_one_l g hOk.2.1
    have h2 : PowerSeries.coeff 1 (PowerSeries.map (k0ToC p) l0) = PowerSeries.coeff 1 g.l := congrArg _ hl0
    rw [PowerSeries.coeff_map, h0, map_zero, h1] at h2
    exact zero_ne_one h2
  have he00 : PowerSeries.constantCoeff (l0.substInvOfIsUnit hl01) = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hE0 : PowerSeries.constantCoeff (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) = 0 := by
    rw [cc_map, he00, map_zero]
  have hE1 : PowerSeries.HasSubst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hE0
  have hL : PowerSeries.HasSubst g.l := PowerSeries.HasSubst.of_constantCoeff_zero' (cc_l g)
  have h3 : PowerSeries.subst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) g.l = PowerSeries.X := by
    have h2 : PowerSeries.subst (l0.substInvOfIsUnit hl01) l0 = PowerSeries.X :=
      PowerSeries.subst_substInvOfIsUnit_right _ hl00 hl01
    have h4 := congrArg (PowerSeries.map (k0ToC p)) h2
    have h4' : PowerSeries.map (k0ToC p) (PowerSeries.subst (l0.substInvOfIsUnit hl01) l0) =
        PowerSeries.subst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) (PowerSeries.map (k0ToC p) l0) :=
      PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' he00) l0
    rw [h4', PowerSeries.map_X] at h4
    rw [← h4]
    exact congrArg _ hl0.symm
  have h5 : PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01) = g.ex := by
    calc PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)
        = PowerSeries.subst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) (PowerSeries.X : PowerSeries ℂ_[p]) :=
          (PowerSeries.subst_X hE1).symm
      _ = PowerSeries.subst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) (PowerSeries.subst g.l g.ex) := by
          rw [ex_l g hex hinv]
      _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.map (k0ToC p) (l0.substInvOfIsUnit hl01)) g.l) g.ex :=
          PowerSeries.subst_comp_subst_apply hL hE1 _
      _ = PowerSeries.subst (PowerSeries.X : PowerSeries ℂ_[p]) g.ex := by rw [h3]
      _ = g.ex := PowerSeries.X_subst _
  exact (coefWf_iff _).2 ⟨l0.substInvOfIsUnit hl01, h5⟩
end Formalism.L2.G.Pend
