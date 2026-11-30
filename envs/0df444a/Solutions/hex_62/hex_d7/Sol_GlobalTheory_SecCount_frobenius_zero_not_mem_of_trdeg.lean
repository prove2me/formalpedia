-- Prove2me | solution 1 for GlobalTheory.SecCount.frobenius_zero_not_mem_of_trdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:48:41.794161+00:00
-- url     : https://prove2.me/submissions/3b41e242-81ab-48c6-b0e6-be88a2c60178

import Mathlib
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Theorems.hex_b2.hex_6f.Thm_GlobalTheory_SecCount_val_ne_zero
import Theorems.hex_dd.hex_c8.Thm_GlobalTheory_SecCount_exists_field_point
import Theorems.hex_fe.hex_d1.Thm_GlobalTheory_SecCount_variables_indep
import Theorems.hex_1c.hex_18.Thm_GlobalTheory_SecCount_sfr_eq_sum
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_SecCount_sfr_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_4d.Thm_Formalism_L2_Pj_CurveLoc_phiZ_fraction_base
import Theorems.hex_f8.hex_7e.Thm_Formalism_L2_Pj_CurveLoc_sfr_zero
import Theorems.hex_1c.hex_91.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sfr_succ_mem_Jid
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SecCount
open MvPolynomial
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ)
variable {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
set_option maxHeartbeats 1000000
namespace GlobalTheory.SecCount
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
    (htr : Algebra.trdeg B.KO Ω ≤ WeightFamilies.dimY D j) (𝔮 : Ideal ↥(Frac0 X la w)) (h𝔮 : 𝔮.IsPrime) (hJ : Jid X la w ≤ 𝔮)
    (hK : RingHom.ker (phiZ X la N Ω gF w) ≤ 𝔮) (k : ℕ) (F : X.Forms)
    (hF : emb X la N F ∈ Vw X la N (addL (wt0 D j) wL k)) (hg : gF F ≠ 0) : CurveLoc.fr0 X la N w k F hF ∉ 𝔮 := by
  classical
  intro hmem
  obtain ⟨L, _, ρ, hρ⟩ := exists_field_point 𝔮 h𝔮
  let σ : Kp X la N →+* L := ρ.comp (algebraMap (Kp X la N) ↥(Frac0 X la w))
  let τ : B.KO →+* Kp X la N := (algebraMap (X.Kl la) (Kp X la N)).comp (algebraMap B.KO (X.Kl la))
  have ht : letI : Algebra B.KO L := (σ.comp τ).toAlgebra
      AlgebraicIndependent B.KO
        (fun p : Idx D j N => σ (algebraMap (Op X la N) (Kp X la N) (Tv X la N p))) := by
    letI : Algebra B.KO (Kp X la N) := τ.toAlgebra
    letI : Algebra B.KO L := (σ.comp τ).toAlgebra
    have : IsScalarTower B.KO (X.Kl la) (Kp X la N) := IsScalarTower.of_algebraMap_eq' rfl
    have h1 := (variables_indep X la N).restrictScalars (R := B.KO) (algebraMap B.KO (X.Kl la)).injective
    exact h1.map' (f := ({ toRingHom := σ, commutes' := fun _ => rfl } : Kp X la N →ₐ[B.KO] L)) σ.injective
  letI : Algebra B.KO L := (σ.comp τ).toAlgebra
  let S : ℕ → X.Forms → Prop := fun k F => emb X la N F ∈ Vw X la N (addL (wt0 D j) wL k)
  let val : ℕ → X.Forms → L := fun k F => if h : S k F then ρ (CurveLoc.fr0 X la N w k F h) else 0
  have hval : ∀ k F (h : S k F), val k F = ρ (CurveLoc.fr0 X la N w k F h) := fun k F h => dif_pos h
  refine val_ne_zero htr gF S val ?_ ?_ ?_ ?_ (fun k => X.inc wL (w k)) (mem_one X la N w) _ ht ?_ ?_ k F hF hg ?_
  · intro k F G h1 h2
    have h3 : S k (F + G) := by
      show emb X la N (F + G) ∈ _
      rw [map_add]; exact Submodule.add_mem _ h1 h2
    refine ⟨h3, ?_⟩
    rw [hval _ _ h1, hval _ _ h2, hval _ _ h3, ← map_add]
    congr 1
    apply Subtype.ext
    show frac X la w k (emb X la N (F + G)) = frac X la w k (emb X la N F) + frac X la w k (emb X la N G)
    rw [map_add, map_add]
  · intro k c F h1
    have e : emb X la N (c • F) = τ c • emb X la N F := by
      rw [emb_smul, ← algebraMap_smul (Kp X la N)]
      rfl
    have h3 : S k (c • F) := by
      show emb X la N (c • F) ∈ _
      rw [e]; exact Submodule.smul_mem _ _ h1
    refine ⟨h3, ?_⟩
    rw [hval _ _ h1, hval _ _ h3]
    show _ = ρ (algebraMap (Kp X la N) ↥(Frac0 X la w) (τ c)) * _
    rw [← map_mul, ← Algebra.smul_def]
    congr 1
    apply Subtype.ext
    show frac X la w k (emb X la N (c • F)) = τ c • frac X la w k (emb X la N F)
    rw [e, map_smul]
  · intro k l F G h1 h2
    have h3 : S (k + l) (F * G) := by
      have h := mul_mem_Vw X la N h1 h2
      rw [wadd_addL_addL, zero_weight_add, ← map_mul] at h
      exact h
    refine ⟨h3, ?_⟩
    rw [hval _ _ h1, hval _ _ h2, hval _ _ h3, ← map_mul]
    congr 1
    apply Subtype.ext
    show frac X la w (k + l) (emb X la N (F * G)) = frac X la w k (emb X la N F) * frac X la w l (emb X la N G)
    rw [frac_mul, map_mul]
  · intro k F h1 h2
    rw [hval _ _ h1]
    refine hρ _ (hK ?_)
    rw [RingHom.mem_ker, CurveLoc.phiZ_fraction_base, h2, map_zero, zero_mul]
  · have h := congrArg ρ (sfr_eq_sum X la N w 0)
    rw [sfr_zero, map_one, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hval _ _ (mem_one X la N w k)]
    rfl
  · intro i
    have h := congrArg ρ (sfr_eq_sum X la N w i.succ)
    rw [hρ _ (hJ (sfr_succ_mem_Jid X la w i)), map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hval _ _ (mem_one X la N w k)]
    rfl
  · rw [hval _ _ hF]
    exact hρ _ hmem
end GlobalTheory.SecCount
