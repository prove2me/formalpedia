-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.exists_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:59.469049+00:00
-- url     : https://prove2.me/submissions/90434714-4d12-4a43-8d87-8425f5b7c5b5

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_43.hex_6c.Thm_GlobalTheory_DegCnt_PosJ_ej_mem
import Theorems.hex_a9.hex_e2.Thm_GlobalTheory_DegCnt_PosJ_exists_isom
import Theorems.hex_f1.hex_17.Thm_GlobalTheory_DegCnt_PosJ_vec_mem
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_DegCnt_PosJ_e_ej
import Theorems.hex_4b.hex_b4.Thm_GlobalTheory_DegCnt_PosJ_X_ej
import Theorems.hex_14.hex_99.Thm_P2M_GlobalTheory_DegCnt_PosJ_e_ej__64ac8e250dcf
import Theorems.hex_c6.hex_1d.Thm_P2M_GlobalTheory_DegCnt_PosJ_e__ej_1aff127fe677
import Theorems.hex_ce.hex_40.Thm_GlobalTheory_DegCnt_PosJ_ist_ej
import Theorems.hex_ce.hex_d0.Thm_GlobalTheory_DegCnt_PosJ_exists_mono
import Theorems.hex_c4.hex_32.Thm_GlobalTheory_DegCnt_PosJ_inN_of
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e6.hex_7e.Thm_GlobalTheory_HL_BlockStab_inv_facts
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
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
noncomputable section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PosJ
open GlobalTheory.HL Matrix Formalism.MainNotions.S.Loc
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
variable (N : NF H r)
set_option maxHeartbeats 800000
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution [FiniteDimensional K V] (u : Matrix (Fin N.j) (Fin N.j) K) (hu : IsUni u) :
    ∃ s ∈ N.Rs, (∀ y ∈ II N.F N.F' ⊔ Submodule.span K {N.F.z} ⊔ N.Ist, s y = y) ∧
      (∀ x y, H.B (s x) (s y) = H.B x y) ∧
      ∃ M S : Matrix (Fin N.j) (Fin N.j) K, IsUni M ∧ IsUni S ∧
        (∀ a, s (ej N.F N.j_le a) = vec (ej N.F N.j_le) M a) ∧
        (∀ a, s (ej N.F' N.j_le a) = vec (ej N.F' N.j_le) S a) ∧
        ∀ a b : Fin N.j, sameBlock N.w.blocks a b = true → a ≠ b → (M * u) a b = 0 := by
  obtain ⟨σ, β, c, hσ, hm, hr, hsb, hc, hW⟩ := exists_mono N
  set e := ej N.F N.j_le with he
  set e' := ej N.F' N.j_le with he'
  let m : Matrix (Fin N.j) (Fin N.j) K := Matrix.of fun a b => if β a = β b then u a b else 0
  have hmu : IsUni m := ⟨fun a b h => by simp [m, hu.1 a b h], fun a => by simp [m, hu.2]⟩
  obtain ⟨M, hM1, hM2, hM3, -, hM4⟩ := BlockStab.inv_facts m hmu
  have hM5 := hM4 β fun a b h => by simp [m, h.ne]
  let d : Fin N.j → V := fun a => (star (c a))⁻¹ • e' (σ a)
  have hσi : ∀ a b, σ a = σ b ↔ a = b := fun a b => ⟨fun h => by rw [← hσ a, h, hσ], fun h => by rw [h]⟩
  have hee : ∀ a b, H.B (e a) (e b) = 0 := fun a b => e_ej _ _ _ _
  have hee' : ∀ a b, H.B (e' a) (e' b) = 0 := fun a b => e_ej _ _ _ _
  have hed : ∀ a b, H.B (e a) (d b) = if a = b then 1 else 0 := fun a b => by
    rcases eq_or_ne a b with h | h
    · simp [d, hW, h, hc, starRingEnd_apply]
    · simp [d, hW, h, hσi, h.symm]
  obtain ⟨s, hiso, hs⟩ := exists_isom H e d M (mᵀ.map star) hee (fun a b => by simp [d, hee']) hed (by
    have : (mᵀ.map star).map star = mᵀ := by ext a b; simp
    rw [this, ← Matrix.transpose_mul, hM1, Matrix.transpose_one])
  have hfix : ∀ y, (∀ b, H.B y (e b) = 0) → (∀ b, H.B y (e' b) = 0) → s y = y := fun y h1 h2 => by
    simp [hs, d, h1, h2]
  let S : Matrix (Fin N.j) (Fin N.j) K := Matrix.of fun p q =>
    star (c (σ q)) * star (m (σ q) (σ p)) * (star (c (σ p)))⁻¹
  have hS : IsUni S := by
    refine ⟨fun p q h => ?_, fun p => by simp [S, hmu.2, hc]⟩
    have : m (σ q) (σ p) = 0 := by
      by_cases h1 : β (σ q) = β (σ p)
      · refine hmu.1 _ _ (lt_of_le_of_ne (not_lt.1 fun h2 => ?_) fun h2 => h.ne' ((hσi _ _).1 h2))
        have := hr _ _ h1 h2
        rw [hσ, hσ] at this
        exact absurd this (not_lt.2 h.le)
      · simp [m, h1]
    simp [S, this]
  have hse : ∀ a, s (e a) = vec e M a := fun a => by simp [hs, hee, hed]
  have hse' : ∀ a, s (e' a) = vec e' S a := fun a => by
    have h1 : ∀ b, H.B (e' a) (e b) = if b = σ a then star (c b) else 0 := fun b => by
      rw [← H.herm, hW]
      rcases eq_or_ne b (σ a) with h | h
      · simp [h, hσ]
      · have : a ≠ σ b := fun h' => h (by rw [h', hσ])
        simp [h, this]
    have h2 : ∀ b, H.B (e' a) (d b) = 0 := fun b => by simp [d, hee']
    have h3 : star (c (σ a)) • d (σ a) = e' a := by
      simp [d, hσ, smul_smul, hc]
    simp only [hs, h1, h2, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [smul_sub, h3, add_sub_cancel]
    simp only [vec, Finset.smul_sum, d, smul_smul]
    refine Fintype.sum_equiv (Function.Involutive.toPerm σ hσ) _ _ fun b => ?_
    change _ = S (σ b) a • e' (σ b)
    simp only [S, Matrix.of_apply, hσ, Matrix.map_apply, Matrix.transpose_apply, mul_assoc]
  have hX : ∀ a, e a ∈ N.F.X := fun a => ej_mem _ _ _ (lt_of_lt_of_le a.2 N.j_le)
  have hX' : ∀ a, e' a ∈ N.F'.X := fun a => ej_mem _ _ _ (lt_of_lt_of_le a.2 N.j_le)
  refine ⟨s, ⟨Subgroup.subset_closure ⟨?_, ?_⟩, ?_⟩, ?_, hiso, M, S, hM3, hS, hse, hse', ?_⟩
  · refine inN_of N.F N.j_le s hiso hM3 hse
      (fun a ha => hfix _ (e_ej _ _ _) (e_ej' N _ ha)) fun y hy => ?_
    simp only [hs, ← he] at hy ⊢
    simp only [hy, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (sub_mem (vec_mem N.F N.j_le M a N.j_le) (hX a))
  · refine inN_of N.F' N.j_le s hiso hS hse'
      (fun a ha => hfix _ (e'_ej N _ ha) (e_ej _ _ _)) fun y hy => ?_
    have hd : ∀ a, H.B y (d a) = 0 := fun a => by
      have : H.B y (e' (σ a)) = 0 := hy _
      simp [d, this]
    have hdX : ∀ a, d a ∈ N.F'.X := fun a => Submodule.smul_mem _ _ (hX' _)
    simp only [hs, hd, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (sub_mem (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hdX b)) (hdX a))
  · refine (mem_fixingSubgroup_iff _).2 fun y hy => ?_
    have hy' := (mem_perp_iff H _ y).1 hy
    exact hfix y (fun b => hy' _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (hX b))))) (fun b => hy' _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (hX' b)))))
  · have : II N.F N.F' ⊔ Submodule.span K {N.F.z} ⊔ N.Ist ≤
        LinearMap.eqLocus (s : V →ₗ[K] V) LinearMap.id := by
      refine sup_le (sup_le (fun y hy => hfix y (X_ej _ _ hy.1) (X_ej _ _ hy.2)) ?_) ?_
      · refine Submodule.span_le.2 ?_
        rintro _ rfl
        exact hfix _ (e_ej _ _ _) (e_ej' N _ N.j_le)
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact hfix _ (fun b => (ist_ej N a ha b).1) (fun b => (ist_ej N a ha b).2)
    exact fun y hy => this hy
  · intro a b hab hne
    have h1 := congrFun (congrFun hM2 a) b
    rw [Matrix.one_apply_ne hne] at h1
    rw [← h1, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : β x = β b
    · simp [m, hx]
    · have : M a x = 0 := by
        rcases lt_or_gt_of_ne hx with h | h
        · exact hM3.1 _ _ (not_le.1 fun h' => absurd (hm _ _ h') (by rw [hsb a b hab]; omega))
        · exact hM5 _ _ (by rw [hsb a b hab]; exact h)
      simp [this]
end GlobalTheory.DegCnt.PosJ
