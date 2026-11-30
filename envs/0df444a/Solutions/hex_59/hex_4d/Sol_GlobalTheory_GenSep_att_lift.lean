-- Prove2me | solution 1 for GlobalTheory.GenSep.att_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:57:11.138547+00:00
-- url     : https://prove2.me/submissions/46eef653-80ca-42d1-924e-71240cde0a6c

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
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GenSep_exists_ne
import Theorems.hex_c0.hex_cc.Thm_GlobalTheory_GenSep_pair_mem
import Theorems.hex_4c.hex_06.Thm_GlobalTheory_GenSep_overGauss
import Theorems.hex_e5.hex_bc.Thm_GlobalTheory_GenSep_kl_eq
import Theorems.hex_cc.hex_58.Thm_GlobalTheory_GenSep_kp_frac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_53.hex_2c.Thm_GlobalTheory_GenSep_exists_att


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
    (htr : Algebra.trdeg B.KO Ω = WeightFamilies.dimY D j)
    (τ : Ω →+* h.T.Fr) (σ : h.T.Fr) (hσ : σ ≠ 0)
    (hb : ∀ a : B.KO, τ (algebraMap B.KO Ω a) = evK (xplus X E hM) la G.N h.ev
      (algebraMap ((xplus X E hM).Kl la) (Kp (xplus X E hM) la G.N) (algebraMap B.KO ((xplus X E hM).Kl la) a)))
    (hc : ∀ (k : ℕ) (F : (xplus X E hM).Forms),
      emb (xplus X E hM) la G.N F ∈ Vw (xplus X E hM) la G.N (addL (wt0 D j) wL k) →
      h.ev (emb (xplus X E hM) la G.N F) = τ (gF F) * σ ^ k)
    {ζ' : PtsG G la} {y' : E.Pt' la} (h' : FromW ζ' y')
    (τ' : Ω →+* h'.T.Fr) (σ' : h'.T.Fr) (hσ' : σ' ≠ 0)
    (hb' : ∀ a : B.KO, τ' (algebraMap B.KO Ω a) = evK (xplus X E hM) la G.N h'.ev
      (algebraMap ((xplus X E hM).Kl la) (Kp (xplus X E hM) la G.N) (algebraMap B.KO ((xplus X E hM).Kl la) a)))
    (hc' : ∀ (k : ℕ) (F : (xplus X E hM).Forms),
      emb (xplus X E hM) la G.N F ∈ Vw (xplus X E hM) la G.N (addL (wt0 D j) wL k) →
      h'.ev (emb (xplus X E hM) la G.N F) = τ' (gF F) * σ' ^ k)
    (heq : ∀ a, valT h.T (τ a) = valT h'.T (τ' a)) (x : ↥(Frac0 (xplus X E hM) la G.w)) :
    ∃ a : Ω, valT h.T (IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) h.s0 (x : Lw (xplus X E hM) la G.w)) =
        valT h.T (τ a) ∧
      valT h'.T (IsLocalization.Away.lift (sec (xplus X E hM) la G.w 0) h'.s0 (x : Lw (xplus X E hM) la G.w)) =
        valT h'.T (τ' a) := by
  obtain ⟨A, hA, h1, h2, h3⟩ := exists_att (kl_eq (xplus X E hM) G.N) (kp_frac (xplus X E hM) G.N) htr
    (exists_ne (xplus X E hM) la G.N G.w gF h.ev h.s0 τ σ hc) (overGauss h gF τ σ hσ hb hc)
    (overGauss h' gF τ' σ' hσ' hb' hc') heq
  exact hA _ (pair_mem (xplus X E hM) la G.N G.w gF h.ev h.s0 τ σ hσ hc h'.ev h'.s0 τ' σ' hσ' hc' A h1 h2 h3 x)
end GlobalTheory.GenSep
