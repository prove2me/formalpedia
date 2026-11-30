-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_proof_acc15b2a2f3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:24:08.371139+00:00
-- url     : https://prove2.me/submissions/f76fe81f-2c54-4dc3-a8ce-74baef2967d7

import Mathlib
import Definitions.hex_53.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSection
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_92.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSectionNotMem
import Theorems.hex_b1.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_coneMap_of_isMultiHomog_ebe03be0054c
import Theorems.hex_a2.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartSectionNotMem_ringKrullDim_ker_coneMap_ba41facb84b4
import Theorems.hex_5f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_of_isArithVar_5640a3c8ef08
import Theorems.hex_65.hex_af.Thm_P2M_GroundTheory_Heights__Heights_SegreChartDim_proof_4e503d72b794
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_chartLift_segre_apply_6eeb1c8817f9
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Heights_segre_chartLift_cde5bc6f2110
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_19.hex_50.Thm_ReciprocityTheory_AnForm_R_comap_of_mem_minimalPrimes_extC
import Theorems.hex_aa.hex_5f.Thm_ReciprocityTheory_AnForm_R_extQ_spec
import Theorems.hex_cb.hex_c4.Thm_ReciprocityTheory_AnForm_R_ringKrullDim_of_mem_minimalPrimes_extC
import Theorems.hex_13.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_dimPIT
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Algebra
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsSectionOn mcPts segre)
open ChartSectionNotMem
namespace GroundTheory.Heights₂.Heights.Targets
namespace ChartSectionNotMem
theorem _root_.solution : ChartSectionNotMem.Statement := by
  classical
  intro K _ _ ι _ P e m σ i A s hP hs J hJ hmem
  obtain ⟨a, -, hsa, hsP⟩ := hs
  have hJmin := mem_segreChartComponents.1 hJ
  have : J.IsPrime := hJmin.1.1
  have hvan : ∀ f : MvPolynomial (Fin m) ℂ,
      (∀ z ∈ mcPts P, segre z i = 1 → eval (fun a => segre z (σ a)) f = 0) → f ∈ J := by
    intro f hf
    apply hJmin.1.2
    rw [segreChartIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨z, hz, hzi, rfl⟩
    exact hf z hz hzi

  let β : MvPolynomial (Σ k, ι k) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval fun q => X (σ.symm (Function.update i q.1 q.2))
  have hβ : ∀ (x : Fin m → ℂ) g, eval x (β g) = eval (chartLift σ i x) g := by
    intro x g
    induction g using MvPolynomial.induction_on with
    | C c => simp [β]
    | add f g hf hg => simp [hf, hg]
    | mul_X f q hf =>
      rw [map_mul, map_mul, map_mul, hf]
      simp [β, chartLift]
  let 𝔮 : Ideal (MvPolynomial (Σ k, ι k) ℂ) := J.comap β
  have : 𝔮.IsPrime := Ideal.comap_isPrime _ J
  have hz0 : ∀ z : (Σ k, ι k) → ℂ, segre z i = 1 → ∀ k, z ⟨k, i k⟩ ≠ 0 := fun z hz k h0 => by
    have : segre z i = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h0
    rw [hz] at this
    exact one_ne_zero this
  have h1 : ∀ k, (X ⟨k, i k⟩ - 1 : MvPolynomial (Σ k, ι k) ℂ) ∈ 𝔮 := by
    intro k
    show β _ ∈ J
    refine hvan _ fun z _ hzi => ?_
    rw [hβ]
    simp [chartLift, hzi]
  have hPq : ∀ g ∈ P, MvPolynomial.map (Int.castRingHom ℂ) g ∈ 𝔮 := by
    intro g hg
    show β _ ∈ J
    refine hvan _ fun z hz hzi => ?_
    rw [hβ]
    have hl : chartLift σ i (fun a => segre z (σ a)) = fun q => (z ⟨q.1, i q.1⟩)⁻¹ * z q := by
      funext q
      rw [chartLift_segre_apply σ i z hzi q.1 q.2, mul_comm]
    rw [hl]
    exact (ReciprocityTheory.ChartRestriction.G.Geo.mcPts_smul hP.2.1.2.1 (fun k => (z ⟨k, i k⟩)⁻¹)
      (fun k => inv_ne_zero (hz0 z hzi k)) hz).2 g hg
  have hs𝔮 : MvPolynomial.map (Int.castRingHom ℂ) s ∈ 𝔮 := hmem

  have hd𝔮 : ringKrullDim (MvPolynomial (Σ k, ι k) ℂ ⧸ 𝔮) = (e : WithBot ℕ∞) := by
    let ψ : MvPolynomial (Σ k, ι k) ℂ →+* MvPolynomial (Fin m) ℂ ⧸ J :=
      (Ideal.Quotient.mk J).comp β.toRingHom
    have hker : RingHom.ker ψ = 𝔮 := by
      ext f
      simp [ψ, 𝔮, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    have hXa : ∀ a : Fin m, ∃ g, ψ g = Ideal.Quotient.mk J (X a) := by
      intro a
      refine ⟨∏ k, X ⟨k, σ a k⟩, ?_⟩
      show Ideal.Quotient.mk J (β _) = _
      rw [Ideal.Quotient.eq]
      refine hvan _ fun z _ hzi => ?_
      have hc := congrFun (segre_chartLift σ i z hzi) (σ a)
      rw [map_sub, hβ, eval_X, map_prod]
      simp only [eval_X]
      rw [show ∏ x, chartLift σ i (fun a => segre z (σ a)) ⟨x, σ a x⟩ =
        segre (chartLift σ i (fun a => segre z (σ a))) (σ a) from rfl, hc, sub_self]
    have hsurj : Function.Surjective ψ := by
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction f using MvPolynomial.induction_on with
      | C c => exact ⟨C c, by simp [ψ, β]⟩
      | add f g hf hg =>
        obtain ⟨f', hf'⟩ := hf
        obtain ⟨g', hg'⟩ := hg
        exact ⟨f' + g', by rw [map_add, hf', hg', map_add]⟩
      | mul_X f a hf =>
        obtain ⟨f', hf'⟩ := hf
        obtain ⟨g', hg'⟩ := hXa a
        exact ⟨f' * g', by rw [map_mul, hf', hg', map_mul]⟩
    rw [← hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
    exact SegreChartDim.proof K ι P e m σ i hP J hJ

  set PQ : Ideal (MvPolynomial (Σ k, ι k) ℚ) := P.map (MvPolynomial.map (Int.castRingHom ℚ)) with hPQ
  have hvar := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isProjVarQ_of_isArithVar hP
  have : PQ.IsPrime := hvar.1.isPrime
  set PC : Ideal (MvPolynomial (Σ k, ι k) ℂ) := P.map (MvPolynomial.map (Int.castRingHom ℂ)) with hPC
  have hext : ReciprocityTheory.AnForm.R.extC PQ = PC := by
    rw [ReciprocityTheory.AnForm.R.extC, hPQ, hPC, Ideal.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun q => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.map_C]
      congr 1
    · simp
  have hdim : ∀ Q ∈ PC.minimalPrimes,
      ringKrullDim (MvPolynomial (Σ k, ι k) ℂ ⧸ Q) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    intro Q hQ
    rw [← hext] at hQ
    rw [ReciprocityTheory.AnForm.R.ringKrullDim_of_mem_minimalPrimes_extC PQ Q hQ]
    exact hvar.2
  have : P.IsPrime := hP.2.1.1
  have hch : ∀ n : ℤ, (C n : MRing ι) ∈ P → n = 0 := by
    intro n hn
    have hn' : n ∈ P.comap (C : ℤ →+* MRing ι) := Ideal.mem_comap.mpr hn
    rw [show P.comap (C : ℤ →+* MRing ι) = ⊥ from hP.2.2.1, Ideal.mem_bot] at hn'
    exact hn'
  have hcomapQ : PQ.comap (MvPolynomial.map (Int.castRingHom ℚ)) = P :=
    (ReciprocityTheory.AnForm.R.extQ_spec P hch).2.1
  have hsQ : ∀ Q ∈ PC.minimalPrimes, MvPolynomial.map (Int.castRingHom ℂ) s ∉ Q := by
    intro Q hQ hsQ
    rw [← hext] at hQ
    have hc := ReciprocityTheory.AnForm.R.comap_of_mem_minimalPrimes_extC PQ Q hQ
    apply hsP
    rw [← hcomapQ, Ideal.mem_comap, ← hc, Ideal.mem_comap, MvPolynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    exact hsQ

  have hθP : PC ≤ RingHom.ker (coneMap (K := K) 𝔮) := by
    obtain ⟨S, hS, hPS⟩ := hP.2.1.2.1
    have hPC' : PC = Ideal.span (MvPolynomial.map (Int.castRingHom ℂ) '' S) := by
      rw [hPC, hPS, Ideal.map_span]
    rw [hPC', Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨b, hb⟩ := hS f hf
    have hfq : MvPolynomial.map (Int.castRingHom ℂ) f ∈ 𝔮 := hPq f (by rw [hPS]; exact Ideal.subset_span hf)
    rw [SetLike.mem_coe, RingHom.mem_ker, coneMap_of_isMultiHomog 𝔮
      (fun d hd k => hb d (MvPolynomial.support_map_subset _ _ hd) k),
      Ideal.Quotient.eq_zero_iff_mem.mpr hfq, map_zero, mul_zero]
  have hsθ : MvPolynomial.map (Int.castRingHom ℂ) s ∈ RingHom.ker (coneMap (K := K) 𝔮) := by
    rw [RingHom.mem_ker, coneMap_of_isMultiHomog 𝔮
      (fun d hd k => hsa d (MvPolynomial.support_map_subset _ _ hd) k),
      Ideal.Quotient.eq_zero_iff_mem.mpr hs𝔮, map_zero, mul_zero]
  have : (RingHom.ker (coneMap (K := K) 𝔮)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, hQθ⟩ := Ideal.exists_minimalPrimes_le hθP
  have : Q.IsPrime := hQ.1.1
  obtain ⟨W, hW, hWθ⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hQθ ((Ideal.span_singleton_le_iff_mem _).2 hsθ))
  have hpit := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.dimPIT ℂ (Σ k, ι k) Q W _ hQ.1.1 (hsQ Q hQ) hW
  rw [hdim Q hQ] at hpit
  have hle : ringKrullDim (MvPolynomial (Σ k, ι k) ℂ ⧸ RingHom.ker (coneMap (K := K) 𝔮)) ≤
      ringKrullDim (MvPolynomial (Σ k, ι k) ℂ ⧸ W) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hWθ) fun x => by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk W f, rfl⟩
  rw [ringKrullDim_ker_coneMap 𝔮 i h1 e hd𝔮] at hle
  have h2 : ((e + Fintype.card K : ℕ) : WithBot ℕ∞) + 1 ≤ ((e + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    calc ((e + Fintype.card K : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim (MvPolynomial (Σ k, ι k) ℂ ⧸ W) + 1 := by
          gcongr
      _ = _ := hpit
  have h3 : e + Fintype.card K + 1 ≤ e + Fintype.card K := by exact_mod_cast h2
  omega
end ChartSectionNotMem
end GroundTheory.Heights₂.Heights.Targets
