-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:12:33.741261+00:00
-- url     : https://prove2.me/submissions/3eba057f-c236-4c89-b568-b4ed55f27280

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_27.hex_97.Thm_GlobalTheory_DegCnt_PosJ_ipow_zero
import Theorems.hex_38.hex_5b.Thm_GlobalTheory_DegCnt_PosJ_ipow_mul
import Theorems.hex_68.hex_57.Thm_GlobalTheory_DegCnt_PosJ_mem_ipow_of
import Theorems.hex_bc.hex_ac.Thm_GlobalTheory_DegCnt_PosJ_star_mem_ipow
import Theorems.hex_e1.hex_45.Thm_GlobalTheory_DegCnt_PosJ_near_of
import Theorems.hex_5c.hex_bf.Thm_GlobalTheory_DegCnt_PosJ_exists_frame
import Theorems.hex_5c.hex_01.Thm_GlobalTheory_DegCnt_PosJ_map_vec
import Theorems.hex_4b.hex_1a.Thm_GlobalTheory_DegCnt_PosJ_uni_mul
import Theorems.hex_2d.hex_22.Thm_GlobalTheory_DegCnt_PosJ_transport
import Theorems.hex_ac.hex_f5.Thm_GlobalTheory_DegCnt_PosJ_exists_elt
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_DegCnt_PosJ_ref_facts
import Theorems.hex_f8.hex_21.Thm_GlobalTheory_DegCnt_PosJ_denom
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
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
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∀ 𝔠 : Ideal (𝓞 K), 𝔠 ≠ ⊥ → (∀ x ∈ 𝔠, ∃ y ∈ 𝔠, (y : K) = star (x : K)) → (∀ x ∈ 𝔠, (N.T : 𝓞 K) ∣ x) → (∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠, ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)), (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧ (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K)) → ∃ s ∈ N.Rs, (∀ y ∈ II N.F N.F' ⊔ Submodule.span K {N.F.z} ⊔ N.Ist, s y = y) ∧ ∀ Λ' : Submodule (𝓞 K) V, Λ' = s • Λ → 𝔠 ^ (2 * r + 2) • (N.P0 ⊓ rs (𝓞 K) (N.F.Xa N.j)) ≤ Λ' ∧ 𝔠 ^ (2 * r + 2) • (N.P0 ⊓ rs (𝓞 K) (N.F'.Xa N.j)) ≤ Λ' ∧ 𝔠 ^ (2 * r + 2) • (Λ' ⊓ rs (𝓞 K) (N.F.Xa N.j)) ≤ N.P0 ∧ 𝔠 ^ (2 * r + 2) • (Λ' ⊓ rs (𝓞 K) (N.F'.Xa N.j)) ≤ N.P0 := by
  intro K V _ _ _ _ _ _ _ _ H _ r N g Λ _ hΛ 𝔠 _ h𝔠 _ hD
  obtain ⟨⟨hU, hF, hF'⟩, -⟩ := hΛ
  obtain ⟨u, hu, u1, u2⟩ := exists_frame N.F N.j_le Λ N.𝔡_ne _ hF.1
  obtain ⟨u', hu', u1', u2'⟩ := exists_frame N.F' N.j_le Λ N.𝔡_ne _ hF'.1
  obtain ⟨s, hs, hfix, hiso, M, S, hM, hS, hse, hse', h0⟩ := exists_elt N u hu
  obtain ⟨p1, p2, p3, p4⟩ := ref_facts N
  obtain ⟨t1, t2⟩ := transport N.F N.j_le s hM hse Λ _ u1 u2
  obtain ⟨t1', t2'⟩ := transport N.F' N.j_le s hS hse' Λ _ u1' u2'
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := fun x hx =>
    ((mem_dual_iff H Λ x).1 (by rw [hU.2]; exact hx)).2
  have hd := denom N 𝔠 (fun l hl h1 h2 x hx y hy => (hD l hl h1 h2 x hx y hy).1) (M * u) (S * u')
    (uni_mul hM hu) (uni_mul hS hu') h0 (fun a b => by
      rw [← map_vec s _ M u hse, ← map_vec s _ S u' hse', hiso]
      refine mem_ipow_of N.𝔡_ne (m := -((r : ℤ) - (a : ℕ))) fun x hx => ?_
      refine mem_ipow_of N.𝔡_ne (m := -((r : ℤ) - (b : ℕ))) fun y hy => ?_
      have h1 := hint _ (u1 a x hx) _ (u1' b _ (star_mem_ipow N.𝔡_ne N.𝔡_star _ y hy))
      rw [neg_add_cancel_left, neg_add_cancel, ipow_zero]
      simpa [starRingEnd_apply] using h1)
  have hq : ∀ A : Matrix (Fin N.j) (Fin N.j) K, (∀ x ∈ 𝔠, ∀ x' ∈ 𝔠, ∀ a b : Fin N.j,
      (x : K) * x' * A b a ∈ ipow N.𝔡 (((r : ℤ) - (a : ℕ)) - ((r : ℤ) - (b : ℕ)))) →
      ∀ x ∈ 𝔠 ^ 2, ∀ a b : Fin N.j, ∀ t ∈ N.aa (Fin.castLE N.j_le a),
        (x : K) * (t * A b a) ∈ N.aa (Fin.castLE N.j_le b) := by
    intro A hA x hx a b t ht
    rw [pow_two] at hx
    refine Submodule.mul_induction_on
      (C := fun x : 𝓞 K => (x : K) * (t * A b a) ∈ N.aa (Fin.castLE N.j_le b)) hx
      (fun p hp q hq => ?_) (fun p q hp hq => ?_)
    · have := ipow_mul N.𝔡_ne ht (hA p hp q hq a b)
      convert this using 1
      · rw [NF.aa]; congr 1; simp
      · push_cast; ring
    · push_cast; rw [add_mul]; exact add_mem hp hq
  have hj := N.j_le
  have n1 := near_of (m := r + 1) _ _ _ _ _ _ (uni_mul hM hu) (𝔠 ^ 2) (hq _ fun x _ x' hx' a b => by
    rw [mul_assoc]; exact Submodule.smul_mem _ x ((hd a b).1 x' hx')) t1 t2 p1 p3 (by omega) (by omega)
  have n2 := near_of (m := r + 1) _ _ _ _ _ _ (uni_mul hS hu') (𝔠 ^ 2) (hq _ fun x hx x' hx' a b => by
    obtain ⟨y, hy, e⟩ := h𝔠 x hx
    obtain ⟨y', hy', e'⟩ := h𝔠 x' hx'
    have := star_mem_ipow N.𝔡_ne N.𝔡_star _ _ ((hd a b).2 y hy y' hy')
    simpa [e, e', star_mul'] using this) t1' t2' p2 p4 (by omega) (by omega)
  rw [← pow_mul, show 2 * (r + 1) = 2 * r + 2 by ring] at n1 n2
  refine ⟨s, hs, hfix, ?_⟩
  rintro _ rfl
  exact ⟨n1.1, n2.1, n1.2, n2.2⟩
end GlobalTheory.DegCnt.PosJ
