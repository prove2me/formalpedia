-- Prove2me | solution 1 for GlobalTheory.DegCnt.SplitIdx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:39.915752+00:00
-- url     : https://prove2.me/submissions/831467c4-879f-435f-b30f-d139761efdc4

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_22.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinorStatement
import Definitions.hex_72.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminant
import Theorems.hex_1e.hex_fd.Thm_GlobalTheory_DegCnt_SplitIdx_gidx_eq_idx
import Theorems.hex_b7.hex_d9.Thm_GlobalTheory_DegCnt_SplitIdx_span_inf
import Theorems.hex_54.hex_06.Thm_GlobalTheory_DegCnt_SplitIdx_Xa_mono
import Theorems.hex_ab.hex_3f.Thm_GlobalTheory_DegCnt_SplitIdx_iso_X
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_DegCnt_SplitIdx_idx_side
import Theorems.hex_6f.hex_4f.Thm_GlobalTheory_DegCnt_SplitIdx_del_sup
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_DegCnt_SplitIdx_bOne_symm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3c.hex_ff.Thm_Formalism_HermitianLatticeCounting_P_Xa_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_DegCnt_DelScale_idx_mul
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_HermLat_isIntegralLat_iff
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_51.hex_6a.Thm_GlobalTheory_T_hermFlagPairLatticeSumDiscriminant_eq_norm_minor
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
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
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.SplitIdx
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.SplitIdx
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → N.bI Λ ≠ 0 ∧ bOne N.F' N.F Λ N.j = N.bI Λ ∧ delBar N.F N.F' Λ * (N.bI Λ : ℝ) ^ 2 = N.Del ∧ 1 ≤ delBar N.F N.F' Λ := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hT
  have G := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  have hD := (GlobalTheory.T.hermFlagPairLatticeSumDiscriminant_eq_norm_minor K V H hK r N g Λ hg hT N.j le_rfl G.2.2.2.2.2.2.2.2.2.2.1).1
  obtain ⟨hS, -, -, hrad, -⟩ := G.1
  obtain ⟨⟨hU, hF, hF'⟩, -⟩ := hT
  have hΛ := ((isUnimod_iff H Λ).1 hU).1
  have hb := bOne_symm H N hS hΛ hF hF'
  obtain ⟨hc0, -, -, -, z1, z2, x1, x2, hz⟩ := hS
  have hII : II N.F' N.F = II N.F N.F' := inf_comm _ _
  set I := II N.F N.F' with hI
  set S := N.F.X ⊔ N.F'.X with hSd
  have hIS : I ≤ S := le_sup_of_le_left inf_le_left
  have o1 : ∀ i ∈ I, ∀ y ∈ S, H.B i y = 0 := fun i hi y hy =>
    (hrad i (Submodule.mem_sup_left (hIS hi))).2 hi y (Submodule.mem_sup_left hy)
  have hr : ∀ x ∈ S, (∀ y ∈ S, H.B x y = 0) ↔ x ∈ I := by
    refine fun v hv => ⟨fun h => (hrad v (Submodule.mem_sup_left hv)).1 ?_, fun h => o1 v h⟩
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.1 hv
    have sw : ∀ a b : V, H.B a b = 0 → H.B b a = 0 := fun a b e => by rw [← H.herm, e, star_zero]
    have a : ∀ y ∈ S, H.B y x' = 0 := fun y hy => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hy
      have := h u (Submodule.mem_sup_left hu)
      rw [map_add, LinearMap.add_apply, iso_X N.F hu (Submodule.mem_sup_left hx), zero_add] at this
      rw [map_add, LinearMap.add_apply, sw _ _ this, iso_X N.F' hx' (Submodule.mem_sup_left hu'), zero_add]
    have b := a _ hz
    rw [map_sub, LinearMap.sub_apply, iso_X N.F' hx' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
      map_smul, LinearMap.smul_apply, zero_sub, neg_eq_zero, smul_eq_mul, mul_eq_zero, or_iff_right hc0] at b
    have c : H.B N.F.z (x + x') = 0 := by
      rw [map_add, b, iso_X N.F hx (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), add_zero]
    have d := sw _ _ (h _ hz)
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, c, smul_zero, sub_zero] at d
    intro w hw
    apply sw
    have : V0 N.F N.F' ≤ LinearMap.ker (H.B.flip (x + x')) := by
      refine sup_le (fun y hy => sw _ _ (h y hy)) (Submodule.span_le.2 ?_)
      rintro _ (rfl | rfl)
      · exact c
      · exact d
    exact this hw
  have spI : Submodule.span K ((rs (𝓞 K) I : Submodule (𝓞 K) V) : Set V) = I := Submodule.span_eq I
  have spS : ∀ A B : Submodule (𝓞 K) V, Submodule.span K ((A ⊔ B : Submodule (𝓞 K) V) : Set V) =
      Submodule.span K (A : Set V) ⊔ Submodule.span K (B : Set V) := fun A B => by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_)
      (sup_le (Submodule.span_mono (le_sup_left (a := A))) (Submodule.span_mono (le_sup_right (b := B))))
    obtain ⟨m, hm, i, hi, rfl⟩ := Submodule.mem_sup.1 hx
    exact Submodule.add_mem_sup (Submodule.subset_span hm) (Submodule.subset_span hi)
  set M := latF N.F Λ N.j ⊔ latF N.F' Λ N.j with hM
  set A := Λ ⊓ rs (𝓞 K) N.F.X with hA
  set A' := Λ ⊓ rs (𝓞 K) N.F'.X with hA'
  have spM : Submodule.span K (M : Set V) = N.F.Xa N.j ⊔ N.F'.Xa N.j := by
    rw [hM, spS, latF, latF, span_inf hΛ, span_inf hΛ]
  have spM' : Submodule.span K (M : Set V) ⊔ I = S := by
    rw [spM, hSd, x1, x2, sup_sup_sup_comm, sup_idem]
  have eB : latA0 N.F N.F' Λ ⊔ latA0 N.F' N.F Λ = (A ⊔ A') ⊔ rs (𝓞 K) I := by
    rw [latA0, latA0, hII, sup_sup_sup_comm, sup_idem]
  have L1 : IsLatMod ((A ⊔ A') ⊔ rs (𝓞 K) I) S I :=
    ⟨⟨_, hΛ.fg.of_le (sup_le inf_le_left inf_le_left), rfl⟩, by
      rw [spS, spS, spI, span_inf hΛ, span_inf hΛ]; exact sup_eq_left.2 hIS⟩
  have L2 : IsLatMod (M ⊔ rs (𝓞 K) I) S I :=
    ⟨⟨_, hΛ.fg.of_le (sup_le inf_le_left inf_le_left), rfl⟩, by rw [spS, spI, spM']⟩
  have hint : IsIntegralLat H ((A ⊔ A') ⊔ rs (𝓞 K) I) := by
    rw [isIntegralLat_iff]
    intro x hx y hy
    obtain ⟨m, hm, i, hi, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨m', hm', i', hi', rfl⟩ := Submodule.mem_sup.1 hy
    have lS : A ⊔ A' ≤ rs (𝓞 K) S := sup_le (fun x hx => Submodule.mem_sup_left (S := N.F.X) hx.2)
      (fun x hx => Submodule.mem_sup_right (T := N.F'.X) hx.2)
    have lΛ : A ⊔ A' ≤ Λ := sup_le inf_le_left inf_le_left
    rw [map_add H.B m i, LinearMap.add_apply, o1 i hi _ (S.add_mem (lS hm') (hIS hi')), add_zero, map_add,
      ← H.herm i' m, o1 i' hi' m (lS hm), star_zero, add_zero]
    have : m ∈ dual H Λ := hU.2.symm ▸ lΛ hm
    exact ((mem_dual_iff H Λ m).1 this).2 m' (lΛ hm')
  obtain ⟨-, p2, p3, p4⟩ := DelScale.main K V H hK _ _ S I hIS hr L1 L2
  have f1 : latF N.F Λ N.j ≤ A := inf_le_inf_left _ fun x hx => Xa_mono N.F N.j_le hx
  have f2 : latF N.F' Λ N.j ≤ A' := inf_le_inf_left _ fun x hx => Xa_mono N.F' N.j_le hx
  have i1 := idx_side N.F N.F' Λ N.j_le (P := latF N.F' Λ N.j ⊔ rs (𝓞 K) I)
    (sup_le (f2.trans inf_le_right) fun x hx => hx.2) le_sup_right
  have i2 := idx_side N.F' N.F Λ N.j_le (P := A ⊔ rs (𝓞 K) I)
    (sup_le inf_le_right fun x hx => hx.1) (hII ▸ le_sup_right)
  have ei : idx ((A ⊔ A') ⊔ rs (𝓞 K) I) (M ⊔ rs (𝓞 K) I) = N.bI Λ * N.bI Λ := by
    rw [← idx_mul (B := A ⊔ (latF N.F' Λ N.j ⊔ rs (𝓞 K) I))
      (by rw [hM, sup_assoc]; exact sup_le_sup_right f1 _)
      (by rw [sup_assoc]; exact sup_le_sup_left (sup_le_sup_right f2 _) _), hM, sup_assoc, i1,
      sup_left_comm A, sup_comm A A', sup_assoc, i2, hb]
    rfl
  rw [gidx_eq_idx (sup_le_sup_right (sup_le_sup f1 f2) _), ei] at p2 p3
  have h0 : I ⊓ Submodule.span K (M : Set V) = ⊥ := by
    rw [spM, eq_bot_iff]
    rintro i ⟨hi, h⟩
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.1 h
    have a : x ∈ I ⊓ N.F.Xa N.j := ⟨⟨Xa_mono N.F N.j_le hx, by
      simpa using N.F'.X.sub_mem hi.2 (Xa_mono N.F' N.j_le hx')⟩, hx⟩
    rw [z1, Submodule.mem_bot] at a
    subst a
    exact z2 ▸ ⟨hi, by simpa using hx'⟩
  rw [del_sup H M I h0 (by rw [spM']; exact o1)] at p3
  refine ⟨fun e => by simp [e] at p2, hb, ?_, ?_⟩
  · rw [delBar, eB, NF.Del, ← hD, normD, p3]
    push_cast
    ring
  · rw [delBar, eB]
    exact (p4 hint).1
end GlobalTheory.DegCnt.SplitIdx
