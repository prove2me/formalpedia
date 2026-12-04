-- Prove2me | solution 1 for GlobalTheory.HeckeSup.phi_mem_liftSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:12.437148+00:00
-- url     : https://prove2.me/submissions/288d99ca-9416-45fd-af6c-ee639ba60a3f

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
import Theorems.hex_47.hex_7c.Thm_GlobalTheory_HeckeSup_chiC_coe
import Theorems.hex_5e.hex_b5.Thm_GlobalTheory_HeckeSup_phi_ratio
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {C : Formalism.L2.Pj.Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m}
  (O : OMDat C R i Unit (fun _ => A.μ0)) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
  {ι : (C.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
  {cE c0 : (C.U ((i : ℕ) + 1) O.s0).Comp → ℂ}
namespace GlobalTheory.HeckeSup
theorem _root_.solution (h0 : ∀ k, c0 k ≠ 0) (hE : O.EquivAt κ cE) (hE0 : O.EquivAt κ c0) {f : C.R ((i : ℕ) + 1)}
    (hf : f ∈ C.cuspA ((i : ℕ) + 1) (wtA κ) κ.n) : O.phi c0 f ∈ liftSub (LiftW R i) (ratio O cE c0) := by
  refine ⟨fun g k hk h => ?_, fun g k k' hk hk' h => ?_⟩
  · have e1 := (hE g k hk f hf).2 h
    have e2 := (hE0 g k hk f hf).2 h
    rw [← chiC_coe] at e1 e2
    rw [phi_ratio O h0, phi_ratio O h0 f, e2, mul_left_comm] at e1
    exact (mul_left_cancel₀ (chiC R i g).ne_zero e1).symm
  · have e1 := (hE0 g k hk f hf).2 h
    have e2 := (hE0 g k' hk' f hf).2 h
    rw [← chiC_coe] at e1 e2
    exact mul_left_cancel₀ (chiC R i g).ne_zero (e1.symm.trans e2)
end GlobalTheory.HeckeSup
