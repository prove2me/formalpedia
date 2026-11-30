-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosJ.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:17:05.259057+00:00
-- url     : https://prove2.me/submissions/9de2324e-4f23-43a5-bc83-aaceb98eaec3

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsProdDenominatorUnitriangularFactors
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Theorems.hex_41.hex_24.Thm_GlobalTheory_DegCnt_PosJ_ipow_add
import Theorems.hex_27.hex_97.Thm_GlobalTheory_DegCnt_PosJ_ipow_zero
import Theorems.hex_38.hex_5b.Thm_GlobalTheory_DegCnt_PosJ_ipow_mul
import Theorems.hex_b1.hex_c5.Thm_GlobalTheory_DegCnt_PosJ_one_mem_ipow
import Theorems.hex_43.hex_6c.Thm_GlobalTheory_DegCnt_PosJ_ej_mem
import Theorems.hex_e4.hex_2b.Thm_GlobalTheory_DegCnt_PosJ_mem_Xa
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory.HL
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.PosJ
theorem _root_.solution (F : FlagD H r) {j : ℕ} (hj : j ≤ r) (L : Submodule (𝓞 K) V) {𝔡 : Ideal (𝓞 K)}
    (h : 𝔡 ≠ ⊥) (k : Fin r → ℤ) (hL : ∀ a : Fin r, HermLat.lead F L a.castSucc = ipow 𝔡 (k a)) :
    ∃ u : Matrix (Fin j) (Fin j) K, IsUni u ∧
      (∀ a, ∀ t ∈ ipow 𝔡 (k (Fin.castLE hj a)), t • vec (ej F hj) u a ∈ L) ∧
      ∀ y ∈ L, y ∈ F.Xa j → ∃ c : Fin j → K, (∀ a, c a ∈ ipow 𝔡 (k (Fin.castLE hj a))) ∧
        y = ∑ a, c a • vec (ej F hj) u a := by
  have hs : ∀ (x : 𝓞 K) (y : V), x • y = (x : K) • y := fun x y => (algebraMap_smul K x y).symm
  have hl : ∀ (a : Fin j) (t : K), t ∈ ipow 𝔡 (k (Fin.castLE hj a)) ↔
      ∃ y ∈ L, y - t • ej F hj a ∈ F.Xa a := by
    intro a t
    rw [← hL, HermLat.lead, Submodule.mem_comap, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, e⟩
      refine ⟨y, hy, ?_⟩
      have e' : y + z = t • ej F hj a := e
      rw [← e']
      simpa using hz
    · rintro ⟨y, hy, hz⟩
      refine ⟨y, hy, -(y - t • ej F hj a), neg_mem hz, ?_⟩
      change _ = t • ej F hj a
      abel
  have h1 : ∀ a : Fin j, ∃ f : V, f - ej F hj a ∈ F.Xa a ∧ ∀ t ∈ ipow 𝔡 (k (Fin.castLE hj a)), t • f ∈ L := by
    intro a
    have h1 : (1 : K) ∈ ipow 𝔡 (-k (Fin.castLE hj a)) * ipow 𝔡 (k (Fin.castLE hj a)) := by
      rw [← ipow_add h, neg_add_cancel]; exact one_mem_ipow 𝔡
    have : ∀ s ∈ ipow 𝔡 (-k (Fin.castLE hj a)) * ipow 𝔡 (k (Fin.castLE hj a)), ∃ f : V,
        f - s • ej F hj a ∈ F.Xa a ∧ ∀ t ∈ ipow 𝔡 (k (Fin.castLE hj a)), t • f ∈ L := by
      intro s hs'
      refine Submodule.mul_induction_on hs' (fun p hp q hq => ?_) ?_
      · obtain ⟨y, hy, hz⟩ := (hl a q).1 hq
        refine ⟨p • y, ?_, fun t ht => ?_⟩
        · rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hz
        · have h3 := ipow_mul h ht hp
          rw [add_neg_cancel, ipow_zero] at h3
          obtain ⟨w, hw⟩ := Submodule.mem_one.1 h3
          rw [smul_smul, ← hw, algebraMap_smul]
          exact L.smul_mem _ hy
      · rintro p q ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
        refine ⟨f + g, ?_, fun t ht => ?_⟩
        · rw [add_smul, add_sub_add_comm]; exact add_mem hf hg
        · rw [smul_add]; exact add_mem (hf' t ht) (hg' t ht)
    simpa using this 1 h1
  choose f hf hfL using h1
  choose c hc hcf using fun a : Fin j => (mem_Xa F hj a.2.le _).1 (hf a)
  have hv : ∀ a, vec (ej F hj) (1 + Matrix.of fun b a => c a b) a = f a := by
    intro a
    simp only [vec, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.of_apply, ← hcf,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel
  refine ⟨1 + Matrix.of fun b a => c a b, ⟨fun a b hab => ?_, fun a => ?_⟩, ?_, ?_⟩
  · simp [Matrix.one_apply_ne hab.ne', hc b a (le_of_lt hab)]
  · simp [hc a a le_rfl]
  · simpa only [hv] using hfL
  · simp only [hv]
    have key : ∀ l, l ≤ j → ∀ y ∈ L, y ∈ F.Xa l → ∃ c : Fin j → K,
        (∀ a, c a ∈ ipow 𝔡 (k (Fin.castLE hj a))) ∧ y = ∑ a, c a • f a := by
      intro l
      induction l with
      | zero =>
        intro _ y _ hy
        obtain ⟨d, hd, rfl⟩ := (mem_Xa F hj (Nat.zero_le _) y).1 hy
        exact ⟨0, fun _ => zero_mem _, by simp [fun b => hd b (Nat.zero_le _)]⟩
      | succ l ih =>
        intro hl' y hyL hy
        obtain ⟨d, hd, e⟩ := (mem_Xa F hj hl' y).1 hy
        let a : Fin j := ⟨l, hl'⟩
        have h3 : y - d a • ej F hj a ∈ F.Xa a := by
          rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
          refine Submodule.sum_mem _ fun b hb => ?_
          rcases lt_or_gt_of_ne (Finset.mem_erase.1 hb).1 with h4 | h4
          · exact Submodule.smul_mem _ _ (ej_mem F hj b h4)
          · rw [hd b h4, zero_smul]; exact Submodule.zero_mem _
        have h4 := (hl a (d a)).2 ⟨y, hyL, h3⟩
        have h5 : y - d a • f a ∈ F.Xa l := by
          have := sub_mem h3 (Submodule.smul_mem _ (d a) (hf a))
          convert this using 1
          rw [smul_sub]; abel
        obtain ⟨c', hc', e'⟩ := ih (by omega) _ (sub_mem hyL (hfL a _ h4)) h5
        refine ⟨c' + Pi.single a (d a), fun b => add_mem (hc' b) ?_, ?_⟩
        · by_cases hb : b = a
          · rw [hb, Pi.single_eq_same]; exact h4
          · rw [Pi.single_eq_of_ne hb]; exact zero_mem _
        · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← e', Pi.single_apply, ite_smul,
            zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          abel
    exact key j le_rfl
end GlobalTheory.DegCnt.PosJ
