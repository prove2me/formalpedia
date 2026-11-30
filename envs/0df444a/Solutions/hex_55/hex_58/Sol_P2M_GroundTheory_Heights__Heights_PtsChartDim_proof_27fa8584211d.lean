-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDim_proof_27fa8584211d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:32.087399+00:00
-- url     : https://prove2.me/submissions/ad78d107-ff06-4498-9613-77a46c260177

import Mathlib
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_00.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDim
import Theorems.hex_5f.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVarQ_of_isArithVar_5640a3c8ef08
import Theorems.hex_dc.hex_60.Thm_P2M_GroundTheory_Heights__Heights_SegreChartDim_minimalPrimes_transfer_3c8e8c5d49f7
import Theorems.hex_ed.hex_04.Thm_P2M_GroundTheory_Heights__Heights_SegreChartDim_ringKrullDim_of_mem_minimalPrimes_chartIdeal_a7d2838e47ea
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_cb.hex_c4.Thm_ReciprocityTheory_AnForm_R_ringKrullDim_of_mem_minimalPrimes_extC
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar)
namespace GroundTheory.Heights₂.Heights
namespace PtsChartDim
theorem _root_.solution : PtsChartDim.Statement := by
  classical
  intro K _ ι _ P e i hP J hJ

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
  have hPCh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal PC := by
    obtain ⟨S, hS, hPS⟩ := hP.2.1.2.1
    refine ⟨MvPolynomial.map (Int.castRingHom ℂ) '' S, ?_, by rw [hPC, hPS, Ideal.map_span]⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha⟩ := hS f hf
    exact ⟨a, fun d hd k => ha d (MvPolynomial.support_map_subset _ _ hd) k⟩

  let g : MvPolynomial (Σ k, ι k) ℂ →+* MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ :=
    (rename (PtsSegreChart.coordEquiv (ι := ι))).toRingHom
  let f : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ →+* MvPolynomial (Σ k, ι k) ℂ :=
    (rename (PtsSegreChart.coordEquiv (ι := ι)).symm).toRingHom
  have hfg : ∀ b, f (g b) = b := fun b => by simp [f, g, rename_rename]
  have hgf : ∀ a, g (f a) = a := fun a => by simp [f, g, rename_rename]
  have hI : PtsSegreChart.ideal P i = (ReciprocityTheory.AnForm.R.chartIdeal PC i).map g := by
    rw [PtsSegreChart.ideal, ReciprocityTheory.AnForm.R.chartIdeal, Ideal.map_sup, Ideal.map_span, hPC, Ideal.map_map,
      ← Set.range_comp]
    congr 3
    funext k
    simp [g]
  obtain ⟨hmin, hd⟩ := SegreChartDim.minimalPrimes_transfer f g (PtsSegreChart.ideal P i)
    (ReciprocityTheory.AnForm.R.chartIdeal PC i)
    (by
      rw [hI, Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, Ideal.mem_comap, hfg]
      exact hb)
    (by rw [hI]; exact Ideal.le_comap_map)
    (fun a => by rw [hgf, sub_self]; exact Ideal.zero_mem _)
    (fun b => by rw [hfg, sub_self]; exact Ideal.zero_mem _) J hJ
  rw [hd]
  exact SegreChartDim.ringKrullDim_of_mem_minimalPrimes_chartIdeal hPCh e hdim i hmin
end PtsChartDim
end GroundTheory.Heights₂.Heights
