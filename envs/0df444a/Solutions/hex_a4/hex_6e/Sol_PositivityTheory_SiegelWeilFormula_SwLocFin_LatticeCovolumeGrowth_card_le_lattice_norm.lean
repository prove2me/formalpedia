-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.card_le_lattice_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:44.055492+00:00
-- url     : https://prove2.me/submissions/1dcae8e8-3ecf-4618-b6e2-b9b44d68dcb1

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin
open scoped TensorProduct Matrix ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
theorem _root_.solution {ι : Type} [Fintype ι] (lam : Measure (Fin n → Fv F v ⊗[F] E)) [lam.IsAddHaarMeasure]
    {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)} (h1 : IsCO L₁) (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (hb : 1 ≤ nu2 lam L₁ L₂ b) (y : ι → Fin n → Fv F v ⊗[F] E) (hy : ∀ i, y i ∈ L₂)
    (hsep : ∀ i j, i ≠ j → b.mulVec (y i) - b.mulVec (y j) ∉ L₁) :
    (Fintype.card ι : ℝ) ≤ nu2 lam L₁ L₂ b := by
  classical
  unfold nu2 at hb ⊢
  set G : Set (Fin n → Fv F v ⊗[F] E) := {x | ∃ y ∈ L₁, ∃ y' ∈ L₂, x = y + b.mulVec y'} with hG
  have hL1m : MeasurableSet (L₁ : Set (Fin n → Fv F v ⊗[F] E)) := h1.1.measurableSet
  set T : ι → Set (Fin n → Fv F v ⊗[F] E) := fun i => (fun x => -b.mulVec (y i) + x) ⁻¹' (L₁ : Set _) with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i => (measurable_const_add _) hL1m
  have hTv : ∀ i, lam (T i) = lam L₁ := fun i => measure_preimage_add lam _ _
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    apply hsep j i (Ne.symm hij)
    have hxi' : -b.mulVec (y i) + x ∈ L₁ := hxi
    have hxj' : -b.mulVec (y j) + x ∈ L₁ := hxj
    have heq : b.mulVec (y j) - b.mulVec (y i) = (-b.mulVec (y i) + x) - (-b.mulVec (y j) + x) := by abel
    rw [heq]; exact L₁.sub_mem hxi' hxj'
  have hsubG : (⋃ i, T i) ⊆ G := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact ⟨-b.mulVec (y i) + x, hi, y i, hy i, by abel⟩
  have hmeas : (Fintype.card ι : ℝ≥0∞) * lam L₁ ≤ lam G := by
    calc (Fintype.card ι : ℝ≥0∞) * lam L₁ = ∑ i, lam (T i) := by
          rw [Finset.sum_congr rfl (fun i _ => hTv i), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = lam (⋃ i, T i) := by rw [measure_iUnion hdisj hTm, tsum_fintype]
      _ ≤ lam G := measure_mono hsubG
  have hpos : lam L₁ ≠ 0 := (h1.1.measure_pos lam ⟨0, L₁.zero_mem⟩).ne'
  have hfin : lam L₁ ≠ ⊤ := h1.2.measure_lt_top.ne
  have hle : (Fintype.card ι : ℝ≥0∞) ≤ lam G / lam L₁ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)).2 hmeas
  have hne : lam G / lam L₁ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hb
    linarith
  have := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_natCast] at this
end PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
