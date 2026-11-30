-- Prove2me | solution 1 for GlobalTheory.DegCnt.FlagDisc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:24:40.686759+00:00
-- url     : https://prove2.me/submissions/444bfdbc-5b8f-4894-9558-402d00b5acf5

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinors
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSmulMemOfMemSpanLattice
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_be.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinor
import Theorems.hex_42.hex_91.Thm_GlobalTheory_DegCnt_FlagDisc_idx_sum
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_DegCnt_FlagDisc_norm_star
import Theorems.hex_d6.hex_8a.Thm_GlobalTheory_DegCnt_FlagDisc_idx_free
import Theorems.hex_28.hex_ad.Thm_GlobalTheory_DegCnt_FlagDisc_iso_Xa
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_DegCnt_FlagDisc_exists_vectors
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_e0.Thm_GlobalTheory_DegCnt_Absorb_exists_ideal
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_DegCnt_DelScale_idx_eq
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_HermLat_isIntegralLat_iff
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_18.hex_95.Thm_GlobalTheory_Mass_DiscOrder_idxN_eq_one
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FlagDisc
open GlobalTheory.DegCnt.DelScale GlobalTheory.DegCnt.Absorb
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.FlagDisc
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∀ l ≤ N.j, N.nD l ≠ 0 → normD N.F N.F' Λ l = N.nD l ∧ 1 ≤ N.nD l := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ _ hΛ l hj hne
  have hr := hj.trans N.j_le
  have hl : l ≤ r + 1 := hr.trans (Nat.le_succ r)
  have hD : Dl N.F N.F' l hl ≠ 0 := fun e => hne (by rw [NF.nD, dif_pos hl, e]; simp)
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨A, hA0, hA⟩ := exists_ideal N hΛ.1 l
    rw [← (hA hl hj hD).1]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e => hA0 (Ideal.absNorm_eq_zero_iff.1 e)
  obtain ⟨hU, hF, hF'⟩ := hΛ.1
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := by
    intro x hx
    rw [← hU.2] at hx
    exact ((mem_dual_iff H Λ x).1 hx).2
  have hfg : Λ.FG := ((isUnimod_iff H Λ).1 hU).1.fg
  obtain ⟨y, M, d1, c1, s1, l1, i1⟩ := exists_vectors N N.F hF hr hl
  obtain ⟨y', M', d2, c2, s2, l2, i2⟩ := exists_vectors N N.F' hF' hr hl
  have m1 : ∀ a, y a ∈ latF N.F Λ l := fun a => l1 (Submodule.subset_span ⟨a, rfl⟩)
  have m2 : ∀ a, y' a ∈ latF N.F' Λ l := fun a => l2 (Submodule.subset_span ⟨a, rfl⟩)
  set P : Matrix (Fin l) (Fin l) K := Matrix.of fun a b => H.B (y a) (y' b) with hP
  have dP : P.det = Dl N.F N.F' l hl := by
    have e : P = M * (Zhat N.F N.F').submatrix (Fin.castLE hl) (Fin.castLE hl) * M'.conjTranspose := by
      ext a b
      simp only [hP, c1, c2, Matrix.of_apply, Matrix.mul_apply, Zhat,
        Matrix.submatrix_apply, Matrix.conjTranspose_apply, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, d1, d2, star_one, one_mul, mul_one, Dl]
  have eG : (Matrix.of fun p q => H.B (Sum.elim y y' p) (Sum.elim y' y q)) =
      Matrix.fromBlocks P 0 0 P.conjTranspose := by
    ext p q
    rcases p with p | p <;> rcases q with q | q
    · rfl
    · exact iso_Xa N.F l (m1 p).2 (m1 q).2
    · exact iso_Xa N.F' l (m2 p).2 (m2 q).2
    · exact (H.herm _ _).symm
  have dG : (Matrix.of fun p q => H.B (Sum.elim y y' p) (Sum.elim y' y q)).det =
      Dl N.F N.F' l hl * star (Dl N.F N.F' l hl) := by
    rw [eG, Matrix.det_fromBlocks_zero₂₁, Matrix.det_conjTranspose, dP]
  have hrg : Set.range (Sum.elim y' y) = Set.range (Sum.elim y y') := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm]
  have mm : ∀ p, Sum.elim y y' p ∈ Λ := by rintro (p | p); exacts [(m1 p).1, (m2 p).1]
  have mm' : ∀ p, Sum.elim y' y p ∈ Λ := by rintro (p | p); exacts [(m2 p).1, (m1 p).1]
  obtain ⟨nd, hi⟩ := idx_free (H := H) (Sum.elim y y') (Sum.elim y' y) hrg (fun p q => hint _ (mm p) _ (mm' q))
    (dG ▸ mul_ne_zero hD (star_ne_zero.2 hD))
  rw [dG, map_mul, norm_star] at hi
  set S := Submodule.span K (Set.range (Sum.elim y y')) with hS
  set L := Submodule.span (𝓞 K) (Set.range (Sum.elim y y')) with hL
  have eS : S = N.F.Xa l ⊔ N.F'.Xa l := by rw [hS, Set.Sum.elim_range, Submodule.span_union, s1, s2]
  have eL : L = Submodule.span (𝓞 K) (Set.range y) ⊔ Submodule.span (𝓞 K) (Set.range y') := by
    rw [hL, Set.Sum.elim_range, Submodule.span_union]
  have rad : ∀ x ∈ S, (∀ y ∈ S, H.B x y = 0) ↔ x ∈ (⊥ : Submodule K V) := fun x hx =>
    ⟨fun h => nd x hx fun q => h _ (Submodule.subset_span (hrg ▸ ⟨q, rfl⟩)), fun h y _ => by
      rw [(Submodule.mem_bot K).1 h]; simp⟩
  set T := latF N.F Λ l ⊔ latF N.F' Λ l with hT
  have hLT : L ≤ T := eL ▸ sup_le_sup l1 l2
  have hTΛ : T ≤ Λ := sup_le inf_le_left inf_le_left
  have sL : Submodule.span K (L : Set V) = S := Submodule.span_span_of_tower _ _ _
  have sT : Submodule.span K (T : Set V) = S := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sL ▸ Submodule.span_mono hLT)
    change T ≤ rs (𝓞 K) S
    rw [eS]
    exact sup_le (fun v hv => Submodule.mem_sup_left hv.2) fun v hv => Submodule.mem_sup_right hv.2
  have LL : IsLatMod L S ⊥ := ⟨⟨L, hfg.of_le (hLT.trans hTΛ), by simp⟩, sL⟩
  have LT : IsLatMod T S ⊥ := ⟨⟨T, hfg.of_le hTΛ, by simp⟩, sT⟩
  obtain ⟨-, -, k1, -⟩ := DelScale.main K V H hK T L S ⊥ bot_le rad LT LL
  obtain ⟨k0, -, -, k2⟩ := DelScale.main K V H hK L L S ⊥ bot_le rad LL LL
  have k3 := (k2 ((isIntegralLat_iff H L).2 fun a ha b hb => hint a (hTΛ (hLT ha)) b (hTΛ (hLT hb)))).2
  rw [hi, Rat.cast_mul, abs_mul, ← sq, sq_eq_sq₀ k0.le (abs_nonneg _)] at k3
  have hd : latF N.F Λ l ⊓ latF N.F' Λ l = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    refine nd v (eS ▸ Submodule.mem_sup_left h1.2) ?_
    rintro (q | q)
    exacts [iso_Xa N.F' l h2.2 (m2 q).2, iso_Xa N.F l h1.2 (m1 q).2]
  have k4 : gidx T L = (Ideal.absNorm N.𝔡 : ℝ) ^ (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)) := by
    rw [gidx, idx_eq L, GlobalTheory.Mass.DiscOrder.idxN_eq_one.2 hLT, eL, idx_sum l1 l2 hd, Nat.cast_one, div_one,
      Nat.cast_mul, i1, i2, mul_comm (2 : ℤ), zpow_mul, zpow_two]
  have h0 : (Ideal.absNorm N.𝔡 : ℝ) ≠ 0 := by exact_mod_cast fun e => N.𝔡_ne (Ideal.absNorm_eq_zero_iff.1 e)
  rw [normD, NF.nD, dif_pos hl, ← k3, k1, k4, zpow_neg, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ h0), one_mul]
end GlobalTheory.DegCnt.FlagDisc
