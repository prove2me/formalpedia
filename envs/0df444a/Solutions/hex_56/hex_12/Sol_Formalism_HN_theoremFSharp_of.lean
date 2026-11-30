-- Prove2me | solution 1 for Formalism.HN.theoremFSharp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:26:13.870973+00:00
-- url     : https://prove2.me/submissions/1338b35f-02a3-4061-8f44-5d86a3722c8a

import Definitions.hex_a6.hex_3e.Def_Formalism_HarderNarasimhan_StatementFrameF
import Definitions.hex_83.hex_22.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameHermSharpB
import Definitions.hex_a9.hex_46.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameLinearAlgebraFirst
import Definitions.hex_89.hex_04.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TheoremFSharp
import Theorems.hex_ab.hex_40.Thm_Formalism_HN_thmF_share
import Theorems.hex_c6.hex_c9.Thm_Formalism_HN_thmF_place
import Theorems.hex_39.hex_03.Thm_Formalism_HN_hilbert_schmidt_zero_map
import Theorems.hex_cf.hex_4c.Thm_Formalism_CorankShareLayerCake_FR_layer_cake_formula
import Theorems.hex_84.hex_2a.Thm_Formalism_HN_frameB_count_lt
import Theorems.hex_df.hex_ee.Thm_Formalism_HN_frameB_hnStep
import Theorems.hex_4b.hex_5d.Thm_Formalism_HN_frameB_integral
import Theorems.hex_fc.hex_2e.Thm_Formalism_HN_frameB_muDef
import Theorems.hex_5b.hex_a4.Thm_Formalism_HN_frameB_muMaxDef
import Theorems.hex_95.hex_03.Thm_Formalism_HN_frameB_muMinDef
import Theorems.hex_94.hex_5a.Thm_Formalism_HN_frameB_rkK_top
import Theorems.hex_b5.hex_31.Thm_Formalism_HN_frameB_sum_sl
import Theorems.hex_e0.hex_66.Thm_Formalism_HN_place_lattice_structure
import Theorems.hex_9c.hex_2f.Thm_Formalism_HN_polygon_extreme_slopes
import Theorems.hex_b5.hex_e5.Thm_Formalism_HN_slope_inequality_mean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Finset Formalism.CorankShareLayerCake.FR
noncomputable section
open Formalism Formalism.HN
set_option maxHeartbeats 4000000
namespace Formalism.HN
theorem _root_.solution (hLA : FrameLA1) : TheoremFSharp := by
  intro K W κ κ₁ I _ _ _ _ _ _ _ _ _ _ _ _ _ _ V ι _ _ _ _ _ _ b' X' cc b X N B h v Y Y' Ball γ
    s u HH e η δ hX' hX hY hY' hccFG hccSpan hNFG hNSpan hR hBN hht hs hu hmax hHH hHH0
    hδ0 hδ1 hcard hBall hγ hF2 he0 he1 hF1 hη
  classical
  have : FiniteDimensional K W := Module.Finite.of_basis b'
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hnR : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hn
  have hδ' : 0 < 1 - δ := by linarith
  have hRR : (0 : ℝ) < ∑ i, (Fintype.card (ι i) : ℝ) := by exact_mod_cast hR

  have hD : 0 < Fintype.card κ := by
    by_contra hD0
    have hκ0 : Fintype.card κ = 0 := by omega
    have hall : (Fintype.card (κ ⊕ κ₁) : ℝ) = 0 := by
      have h1 : (1 - δ) * (Fintype.card (κ ⊕ κ₁) : ℝ) ≤ 0 := by
        rw [hκ0, Nat.cast_zero] at hcard; exact hcard
      have h2 : (0:ℝ) ≤ (Fintype.card (κ ⊕ κ₁) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hemp : IsEmpty (κ ⊕ κ₁) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hall)
    have hz : ∀ i, Matrix.toEuclideanLin (Ball i) = 0 := by
      intro i; apply LinearMap.ext; intro x; ext k; exact isEmptyElim k
    have hF2' := hF2
    simp only [hz, hilbert_schmidt_zero_map, finrank_euclideanSpace] at hF2'
    nlinarith

  have hLN : ∀ i, IsLat (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) := fun i =>
    (place_lattice_structure K (V i) (ι i) (b i) (X i) (hX i) (N i) (hNFG i)).1
  have hrkN : ∀ i, rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) =
      Module.finrank ℚ K * Fintype.card (ι i) := fun i => by
    rw [(place_lattice_structure K (V i) (ι i) (b i) (X i) (hX i) (N i) (hNFG i)).2.1,
      frameB_rkK_top (b i) (N i) (hNSpan i)]
  have hLcc : IsLat (Formalism.HermitianLatticesTheory.realize b' X') cc := (place_lattice_structure K W κ b' X' hX' cc hccFG).1
  have hrkcc : rk (Formalism.HermitianLatticesTheory.realize b' X') cc = Module.finrank ℚ K * Fintype.card κ := by
    rw [(place_lattice_structure K W κ b' X' hX' cc hccFG).2.1, frameB_rkK_top b' cc hccSpan]
  have hNne : ∀ i, Fintype.card (ι i) ≠ 0 → N i ≠ ⊥ := by
    intro i hci h0
    have hc := frameB_rkK_top (b i) (N i) (hNSpan i)
    rw [h0] at hc
    have h00 : rkK (⊥ : Submodule (𝓞 K) (V i)) = 0 := by simp [rkK]
    omega
  have hccne : cc ≠ ⊥ := by
    intro h0
    have hc := frameB_rkK_top b' cc hccSpan
    rw [h0] at hc
    have h00 : rkK (⊥ : Submodule (𝓞 K) W) = 0 := by simp [rkK]
    omega

  let θ : ℝ → I → ℝ := fun τ i => (s - τ + h i - slopeNormalisingConstant K) / 2
  let Nt : ℝ → ∀ i, Submodule (𝓞 K) (V i) := fun τ i =>
    hnStep (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) (θ τ i)
  have hNtle : ∀ τ i, Nt τ i ≤ N i := fun τ i =>
    (frameB_hnStep _ _ _ _ _ (hLN i) (θ τ i)).1.1
  have hNtFG : ∀ τ i, (Nt τ i).FG := fun τ i => Submodule.FG.of_le (hNFG i) (hNtle τ i)
  have hrkNt : ∀ τ i, rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (Nt τ i) =
      Module.finrank ℚ K * rkK (Nt τ i) := fun τ i =>
    (place_lattice_structure K (V i) (ι i) (b i) (X i) (hX i) (Nt τ i) (hNtFG τ i)).2.1
  have hcor : ∀ τ, 0 ≤ τ → (∑ i, ((Fintype.card (ι i) : ℝ) - rkK (Nt τ i))) ≤
      (u / (u + τ)) * ∑ i, (Fintype.card (ι i) : ℝ) := by
    intro τ hτ
    have hsh := thmF_share (fun i => rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i))
      (fun i j => 2 * slopeList (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) j + slopeNormalisingConstant K - h i)
      s u τ hu hτ ?_ ?_
    · have hfilt : ∀ i, ((univ.filter (fun j => 2 * slopeList (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) j +
          slopeNormalisingConstant K - h i < s - τ)).card : ℝ) =
          (Module.finrank ℚ K : ℝ) * ((Fintype.card (ι i) : ℝ) - rkK (Nt τ i)) := by
        intro i
        rw [Finset.filter_congr (q := fun j => slopeList (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) j < θ τ i)
          (fun j _ => by simp only [θ]; constructor <;> intro hj <;> linarith),
          frameB_count_lt _ (N i) (hLN i) (θ τ i)]
        change (rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) : ℝ) -
          rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (Nt τ i) = _
        rw [hrkN i, hrkNt τ i]
        push_cast; ring
      simp only [hfilt, hrkN] at hsh
      push_cast at hsh
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc] at hsh
      have := le_of_mul_le_mul_left hsh hnR
      linarith
    · have hx : ∀ i, ∑ j, (2 * slopeList (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) j + slopeNormalisingConstant K -
          h i) = (Module.finrank ℚ K : ℝ) *
          ((Fintype.card (ι i) : ℝ) * (muDef (b i) (X i) (N i) - h i)) := by
        intro i
        by_cases hci : Fintype.card (ι i) = 0
        · have h0 : rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) = 0 := by rw [hrkN i, hci, mul_zero]
          have : IsEmpty (Fin (rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i))) := by
            rw [h0]; exact Fin.isEmpty'
          simp [hci]
        · simp_rw [add_sub_assoc]
          rw [frameB_sum_sl _ (N i) (hLN i)
              (by rw [hrkN i]; exact (Nat.mul_pos hn (Nat.pos_of_ne_zero hci)).ne'),
            hrkN i, frameB_muDef]
          push_cast; ring
      rw [Finset.sum_congr rfl fun i _ => hx i, ← Finset.mul_sum]
      simp only [hrkN]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hs) hnR.le
    · intro i j
      by_cases hci : Fintype.card (ι i) = 0
      · exfalso
        have hj : (j : ℕ) < rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) := j.isLt
        have h0 : rk (Formalism.HermitianLatticesTheory.realize (b i) (X i)) (N i) = 0 := by rw [hrkN i, hci, mul_zero]
        omega
      · have hext := ((polygon_extreme_slopes _ _ _ _ (N i) (hLN i) (hNne i hci)).1 j).2
        have hm := hmax i
        rw [frameB_muMaxDef] at hm
        linarith

  let θ' : ℝ → ℝ := fun τ => (s - τ - slopeNormalisingConstant K) / 2
  let St : ℝ → Submodule (𝓞 K) W := fun τ => hnStep (Formalism.HermitianLatticesTheory.realize b' X') cc (θ' τ)
  let M : ℝ → Submodule (𝓞 K) W := fun τ => ⨆ i, (Nt τ i).map ((B i).restrictScalars (𝓞 K))
  have hMle : ∀ τ, M τ ≤ St τ := by
    intro τ
    refine iSup_le fun i => ?_
    by_cases h0 : (Nt τ i).map ((B i).restrictScalars (𝓞 K)) = ⊥
    · rw [h0]; exact bot_le
    · have hBi : B i ≠ 0 := by
        intro hb; apply h0
        refine eq_bot_iff.2 ?_
        rintro _ ⟨y, _, rfl⟩
        simp [hb]
      have hNt0 : Nt τ i ≠ ⊥ := by
        intro h'; apply h0; rw [h']; exact Submodule.map_bot _
      have hsi := (slope_inequality_mean K (V i) (ι i) W κ (b i) (X i) b' X' (hX i) hX' (B i)
        (Nt τ i) (hNtFG τ i) h0).1
      have hst := (frameB_hnStep _ _ _ _ _ (hLN i) (θ τ i)).2.1 hNt0
      have hhi := hht i hBi
      refine (frameB_hnStep _ _ _ _ _ hLcc (θ' τ)).2.2.1 _ ?_ h0 ?_
      · exact le_trans (Submodule.map_mono (hNtle τ i)) (hBN i)
      · rw [frameB_muMinDef, frameB_muMinDef] at hsi
        simp only [θ, θ'] at hst ⊢
        linarith
  have hStle : ∀ τ, St τ ≤ cc := fun τ => (frameB_hnStep _ _ _ _ _ hLcc (θ' τ)).1.1
  have hStFG : ∀ τ, (St τ).FG := fun τ => Submodule.FG.of_le hccFG (hStle τ)
  have hrkSt : ∀ τ, rk (Formalism.HermitianLatticesTheory.realize b' X') (St τ) = Module.finrank ℚ K * rkK (St τ) :=
    fun τ => (place_lattice_structure K W κ b' X' hX' (St τ) (hStFG τ)).2.1
  have hrkM : ∀ τ, rkK (M τ) ≤ rkK (St τ) := fun τ =>
    Submodule.finrank_mono (Submodule.span_mono (SetLike.coe_subset_coe.2 (hMle τ)))

  let w : ℝ → ℝ := fun τ => (1 - δ)⁻¹ * (η + 4 * (u / (u + τ)) + 4 * Real.sqrt e)
  have hplace : ∀ τ, 0 ≤ τ → (Fintype.card κ : ℝ) - rkK (M τ) ≤ w τ * Fintype.card κ := by
    intro τ hτ
    have h1 := thmF_place hLA b' b B v Y Y' Ball γ e η (u / (u + τ)) (Nt τ) hY hY' hγ hR hBall
      hF2 he0 he1 hη hF1 (hcor τ hτ)
    have hc0 : 0 ≤ η + 4 * (u / (u + τ)) + 4 * Real.sqrt e := by
      have := div_nonneg hu (by linarith : (0:ℝ) ≤ u + τ)
      have := Real.sqrt_nonneg e
      linarith
    have hA : (Fintype.card (κ ⊕ κ₁) : ℝ) ≤ (1 - δ)⁻¹ * Fintype.card κ := by
      rw [le_inv_mul_iff₀ hδ']; exact hcard
    have h2 := mul_le_mul_of_nonneg_left hA hc0
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = w τ * Fintype.card κ := by simp only [w]; ring

  have hcnt : ∀ τ ∈ Set.Icc (0 : ℝ) HH,
      ((univ.filter (fun j => 2 * slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j + slopeNormalisingConstant K < s - τ)).card : ℝ)
        ≤ w τ * (rk (Formalism.HermitianLatticesTheory.realize b' X') cc : ℕ) := by
    intro τ hτ
    rw [Finset.filter_congr (q := fun j => slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j < θ' τ)
      (fun j _ => by simp only [θ']; constructor <;> intro hj <;> linarith),
      frameB_count_lt _ cc hLcc (θ' τ)]
    change (rk (Formalism.HermitianLatticesTheory.realize b' X') cc : ℝ) - rk (Formalism.HermitianLatticesTheory.realize b' X') (St τ) ≤ _
    rw [hrkcc, hrkSt τ]
    push_cast
    have h1 := hplace τ hτ.1
    have h2 : (rkK (M τ) : ℝ) ≤ rkK (St τ) := by exact_mod_cast hrkM τ
    have h3 : (Fintype.card κ : ℝ) - rkK (St τ) ≤ w τ * Fintype.card κ := by linarith
    nlinarith
  have hlow : ∀ j, s - HH ≤ 2 * slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j + slopeNormalisingConstant K := by
    intro j
    have hext := ((polygon_extreme_slopes _ _ _ _ cc hLcc hccne).1 j).1
    rw [frameB_muMinDef] at hHH
    linarith
  have hwc : ContinuousOn w (Set.uIcc 0 HH) ∧ (∫ τ in (0:ℝ)..HH, w τ) =
      (1 - δ)⁻¹ * (4 * u * Real.log (1 + HH / u) + (η + 4 * Real.sqrt e) * HH) := by
    rcases lt_or_eq_of_le hu with hu' | hu'
    · have h4cont : ContinuousOn (fun τ : ℝ => 4 * (u / (u + τ))) (Set.uIcc 0 HH) := by
        rw [Set.uIcc_of_le hHH0]
        refine continuousOn_const.mul
          (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
        intro τ hτ
        have := hτ.1
        exact (by linarith : (0 : ℝ) < u + τ).ne'
      have hweq : w = fun τ => (1 - δ)⁻¹ * (η + 4 * Real.sqrt e) +
          (1 - δ)⁻¹ * (4 * (u / (u + τ))) := by
        funext τ; simp only [w]; ring
      rw [hweq]
      refine ⟨continuousOn_const.add (continuousOn_const.mul h4cont), ?_⟩
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (h4cont.intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, frameB_integral u HH hu' hHH0, smul_eq_mul]
      ring
    · have hweq : w = fun _ => (1 - δ)⁻¹ * (η + 4 * Real.sqrt e) := by
        funext τ; simp only [w, ← hu', zero_div, mul_zero, add_zero]
      rw [hweq]
      refine ⟨continuousOn_const, ?_⟩
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [← hu', mul_zero, zero_mul, zero_add, sub_zero]
      ring
  have hwint : IntervalIntegrable w MeasureTheory.volume 0 HH := hwc.1.intervalIntegrable
  have hminint : IntervalIntegrable (fun τ => min 1 (w τ)) MeasureTheory.volume 0 HH :=
    ContinuousOn.intervalIntegrable (u := fun τ => min 1 (w τ))
      (continuous_min.comp_continuousOn (continuousOn_const.prodMk hwc.1))
  have hrkpos : 0 < rk (Formalism.HermitianLatticesTheory.realize b' X') cc := by rw [hrkcc]; exact Nat.mul_pos hn hD
  have hLC := layer_cake_formula (rk (Formalism.HermitianLatticesTheory.realize b' X') cc)
    (fun j => 2 * slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j + slopeNormalisingConstant K) s HH w hrkpos hHH0 hlow
    hminint hcnt
  have hmean : (∑ j, (2 * slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j + slopeNormalisingConstant K)) /
      (rk (Formalism.HermitianLatticesTheory.realize b' X') cc : ℝ) = muDef b' X' cc := by
    rw [frameB_sum_sl _ cc hLcc hrkpos.ne', frameB_muDef]
    have : (rk (Formalism.HermitianLatticesTheory.realize b' X') cc : ℝ) ≠ 0 := by exact_mod_cast hrkpos.ne'
    field_simp
  rw [hmean] at hLC
  have hle := intervalIntegral.integral_mono_on hHH0 hminint hwint
    (fun τ _ => min_le_right 1 (w τ))
  have hI := hwc.2
  linarith
end Formalism.HN
