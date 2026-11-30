-- Prove2me | solution 1 for GlobalTheory.GenSep.overGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:37:23.518332+00:00
-- url     : https://prove2.me/submissions/104cac9c-2544-4548-8536-eb69a698f314

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_97.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AlgebraMapMemMax
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Theorems.hex_93.hex_37.Thm_GlobalTheory_GenSep_ev_sec
import Theorems.hex_2d.hex_6c.Thm_GlobalTheory_GenSep_valT_nonneg
import Theorems.hex_a6.hex_0f.Thm_GlobalTheory_GenSep_valT_pos_iff
import Theorems.hex_e1.hex_1f.Thm_GlobalTheory_GenSep_evK_op
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0
open GlobalTheory GlobalTheory.GenSep
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {ζ : PtsG G la} {y : E.Pt' la} (h : FromW ζ y)
namespace GlobalTheory.GenSep
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : (xplus X E hM).Forms →ₐ[B.KO] Ω)
    (τ : Ω →+* h.T.Fr) (σ : h.T.Fr) (hσ : σ ≠ 0)
    (hb : ∀ a : B.KO, τ (algebraMap B.KO Ω a) = evK (xplus X E hM) la G.N h.ev
      (algebraMap ((xplus X E hM).Kl la) (Kp (xplus X E hM) la G.N) (algebraMap B.KO ((xplus X E hM).Kl la) a)))
    (hc : ∀ (k : ℕ) (F : (xplus X E hM).Forms),
      emb (xplus X E hM) la G.N F ∈ Vw (xplus X E hM) la G.N (addL (wt0 D j) wL k) →
      h.ev (emb (xplus X E hM) la G.N F) = τ (gF F) * σ ^ k) :
    OverGauss la ((algebraMap (Op (xplus X E hM) la G.N) (Kp (xplus X E hM) la G.N)).comp
        (algebraMap (Pol (xplus X E hM) la G.N) (Op (xplus X E hM) la G.N)))
      (algebraMap ((xplus X E hM).Kl la) (Kp (xplus X E hM) la G.N))
      (fun k => gF ((xplus X E hM).inc wL (G.w k))) (valT h.T) τ (evK (xplus X E hM) la G.N h.ev) := by
  have := h.loc
  refine ⟨fun Q => ?_, fun Q => ?_, hb, fun i => ?_⟩
  · rw [RingHom.comp_apply, evK_op]
    exact valT_nonneg _ _
  · rw [RingHom.comp_apply, evK_op, valT_pos_iff, isUnit_map_iff, isUnit_map_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff (Op (xplus X E hM) la G.N) (gI (xplus X E hM) la G.N),
      ← MvPolynomial.mem_map_C_iff]
    exact not_not
  · have e := ev_sec (xplus X E hM) la G.N G.w gF h.ev τ σ hc i.succ
    rw [h.onS i] at e
    exact (mul_eq_zero.1 e.symm).resolve_right hσ
end GlobalTheory.GenSep
