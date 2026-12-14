-- Prove2me | solution 1 for GlobalTheory.LatticeMembershipValuation.pr_mem_of_valuation_le
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:14:18.152543+00:00
-- url     : https://prove2.me/submissions/1df1a8a5-30f0-43ef-813e-d945e61f0fe1

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqUniformizerAndUnitAtPrime
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_b6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnMemLatticeIffIdeal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_fb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMatrixOfIsLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.LatticeMembershipValuation
open GlobalTheory.FinPl (SplitPt Frame)
open GlobalTheory.SeeSaw (idV FI)
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k)

theorem solution {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : Formalism.L2.NTheta.IsIdemAt p.e w) {a : D.host.E}
    (ha : w.valuation D.host.E a ≤ 1) : p.pr (incA D a) ∈ 𝒪[k] := by
  have hA : ∀ b : 𝓞 D.host.E,
      p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E b)) ∈ 𝒪[k] := by
    intro b
    have hb : IsIntegral ℤ ((p.pr.comp (incA D)) (algebraMap (𝓞 D.host.E) D.host.E b)) :=
      (NumberField.RingOfIntegers.isIntegral_coe b).map (p.pr.comp (incA D)).toIntAlgHom
    exact (Valuation.integer.integers _).mem_of_integral hb.tower_top
  have hB : ∀ c : 𝓞 D.host.E, c ∉ w.asIdeal →
      (p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E c)))⁻¹ ∈ 𝒪[k] := by
    intro c hc
    have hc0 : c ≠ 0 := fun h => hc (h ▸ w.asIdeal.zero_mem)
    have h2 : p.pr (incA D ((c : D.host.E)⁻¹)) ∈ 𝒪[k] := by
      rw [p.int_iff, p.sec_pr]
      by_contra h
      exact hc ((hw.2 c hc0).2 h)
    have h3 : p.pr (incA D ((c : D.host.E)⁻¹)) =
        (p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E c)))⁻¹ :=
      map_inv₀ (p.pr.comp (incA D)) (c : D.host.E)
    rw [← h3]
    exact h2
  have hne : ∀ c : 𝓞 D.host.E, c ≠ 0 →
      p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E c)) ≠ 0 := by
    intro c hc
    have hc' : algebraMap (𝓞 D.host.E) D.host.E c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E)]
      exact hc
    exact (map_ne_zero (p.pr.comp (incA D))).2 hc'
  obtain ⟨n, d, h | h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := D.host.E) a
  · have hd0 : (d : 𝓞 D.host.E) ≠ 0 := fun h0 => d.2 (h0 ▸ w.asIdeal.zero_mem)
    have hfa : p.pr (incA D a) =
        p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E n)) *
          (p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E d)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hne _ hd0), ← h]
      simp only [map_mul]
    rw [hfa]
    exact Subring.mul_mem _ (hA n) (hB d d.2)
  · -- a * n = d with d ∉ w forces n ∉ w
    have hd1 : w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E d) = 1 := by
      apply le_antisymm (w.valuation_le_one _)
      rw [← not_lt, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact d.2
    have hn : n ∉ w.asIdeal := by
      intro hn
      have hlt : w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E n) < 1 :=
        (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 hn
      have : w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E d) < 1 := by
        rw [← h, map_mul]
        calc w.valuation D.host.E a * w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E n)
            ≤ 1 * w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E n) :=
              mul_le_mul_of_nonneg_right ha zero_le
          _ < 1 := by rw [one_mul]; exact hlt
      rw [hd1] at this
      exact lt_irrefl _ this
    have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ w.asIdeal.zero_mem)
    have hfa : p.pr (incA D a) =
        p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E d)) *
          (p.pr (incA D (algebraMap (𝓞 D.host.E) D.host.E n)))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hne _ hn0), ← h]
      simp only [map_mul]
    rw [hfa]
    exact Subring.mul_mem _ (hA d) (hB n hn)
