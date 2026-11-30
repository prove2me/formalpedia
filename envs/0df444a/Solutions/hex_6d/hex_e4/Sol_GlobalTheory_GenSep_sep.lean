-- Prove2me | solution 1 for GlobalTheory.GenSep.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:45.671272+00:00
-- url     : https://prove2.me/submissions/467155b5-53f1-445d-b4ee-c5daae13aa16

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
import Theorems.hex_88.hex_68.Thm_GlobalTheory_GenSep_exists_ratio
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GenSep_exists_ne
import Theorems.hex_02.hex_d5.Thm_GlobalTheory_GenSep_nval_lt_of_pos
import Theorems.hex_3b.hex_fd.Thm_GlobalTheory_GenSep_pos_iff_mem
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_GenSep_att_lift
import Theorems.hex_74.hex_95.Thm_GlobalTheory_GenSep_val_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8f.hex_a8.Thm_GlobalTheory_GenSep_exists_sep
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
    (htr : Algebra.trdeg B.KO Ω = WeightFamilies.dimY D j) (hB : CurveLoc.BirAt (xplus X E hM) G.N G.w gF)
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
      h'.ev (emb (xplus X E hM) la G.N F) = τ' (gF F) * σ' ^ k) (hne : ζ ≠ ζ') :
    ∃ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u),
      h.ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧ h'.ev (emb (xplus X E hM) la G.N (X.inc u F')) ≠ 0 ∧
      nval h.T.V 1 (h.ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval h.T.V 1 (h.ev (emb (xplus X E hM) la G.N (X.inc u F))) ∧
      nval h'.T.V 1 (h'.ev (emb (xplus X E hM) la G.N (X.inc u F'))) <
        nval h'.T.V 1 (h'.ev (emb (xplus X E hM) la G.N (X.inc u F)) -
          h'.ev (emb (xplus X E hM) la G.N (X.inc u F'))) := by
  have hv : (valT h.T).comap τ ≠ (valT h'.T).comap τ' := by
    intro hv
    have heq : ∀ a, valT h.T (τ a) = valT h'.T (τ' a) := fun a => DFunLike.congr_fun hv a
    refine hne (MaximalSpectrum.ext (Ideal.ext fun a => ?_))
    obtain ⟨x, hx⟩ := toOsK_surjective (xplus X E hM) la G.w a
    obtain ⟨b, hb1, hb2⟩ := att_lift h gF htr τ σ hσ hb hc h' τ' σ' hσ' hb' hc' heq x
    rw [← pos_iff_mem h x a hx, ← pos_iff_mem h' x a hx, hb1, hb2, heq]
  obtain ⟨a, ha, ha'⟩ := exists_sep _ _ (val_one h gF htr τ σ hσ hb hc) (val_one h' gF htr τ' σ' hσ' hb' hc') hv
  obtain ⟨m, p, q, hp, hpq⟩ := exists_ratio (xplus X E hM) G.N G.w gF hB
    (exists_ne (xplus X E hM) la G.N G.w gF h.ev h.s0 τ σ hc) a
  have hpq' : a * gF (X.inc _ p) = gF (X.inc _ q) := hpq
  have e1 : h.ev (emb (xplus X E hM) la G.N (X.inc _ p)) = _ := hc m _ (emb_mem_Vw (xplus X E hM) la G.N _ p)
  have e2 : h.ev (emb (xplus X E hM) la G.N (X.inc _ q)) = _ := hc m _ (emb_mem_Vw (xplus X E hM) la G.N _ q)
  have e3 : h'.ev (emb (xplus X E hM) la G.N (X.inc _ p)) = _ := hc' m _ (emb_mem_Vw (xplus X E hM) la G.N _ p)
  have e4 : h'.ev (emb (xplus X E hM) la G.N (X.inc _ q)) = _ := hc' m _ (emb_mem_Vw (xplus X E hM) la G.N _ q)
  have n1 : h.ev (emb (xplus X E hM) la G.N (X.inc _ p)) ≠ 0 := by
    rw [e1]; exact mul_ne_zero ((map_ne_zero τ).2 hp) (pow_ne_zero _ hσ)
  have n2 : h'.ev (emb (xplus X E hM) la G.N (X.inc _ p)) ≠ 0 := by
    rw [e3]; exact mul_ne_zero ((map_ne_zero τ').2 hp) (pow_ne_zero _ hσ')
  refine ⟨_, q, p, n1, n2, ?_, ?_⟩
  · have e : h.ev (emb (xplus X E hM) la G.N (X.inc _ q)) = τ a * h.ev (emb (xplus X E hM) la G.N (X.inc _ p)) := by
      rw [e1, e2, ← hpq', map_mul, mul_assoc]
    rw [e]
    exact nval_lt_of_pos h.T n1 ha
  · have e : h'.ev (emb (xplus X E hM) la G.N (X.inc _ q)) - h'.ev (emb (xplus X E hM) la G.N (X.inc _ p)) =
        τ' (a - 1) * h'.ev (emb (xplus X E hM) la G.N (X.inc _ p)) := by
      rw [e3, e4, ← hpq', map_mul, map_sub, map_one]
      ring
    rw [e]
    exact nval_lt_of_pos h'.T n2 ha'
end GlobalTheory.GenSep
