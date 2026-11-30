-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.kill_ideal_P0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:14.467138+00:00
-- url     : https://prove2.me/submissions/197e3767-f078-49d7-8d9a-03333b7773bc

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Theorems.hex_90.hex_30.Thm_GlobalTheory_DegCnt_Kill_unit_ne
import Theorems.hex_be.hex_e8.Thm_P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
import Theorems.hex_ac.hex_ac.Thm_GlobalTheory_DegCnt_Kill_absorbs_zero
import Theorems.hex_7b.hex_49.Thm_GlobalTheory_DegCnt_Kill_absorbs_of_dvd
import Theorems.hex_47.hex_5b.Thm_GlobalTheory_DegCnt_Kill_absorbs_pair
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_DegCnt_Kill_swap0
import Theorems.hex_06.hex_58.Thm_P2M_GlobalTheory_DegCnt_Kill_e_e__high_98485f19d20b
import Theorems.hex_34.hex_4a.Thm_P2M_GlobalTheory_DegCnt_Kill_z_e__2b600df13fe6
import Theorems.hex_a1.hex_a8.Thm_GlobalTheory_DegCnt_Kill_P0_eq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_33.Thm_GlobalTheory_DegCnt_BlockMinor_entry_symm
import Theorems.hex_d1.hex_71.Thm_GlobalTheory_DegCnt_BlockMinor_exists_entry
import Theorems.hex_1b.hex_37.Thm_GlobalTheory_DegCnt_Monomial_monomial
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (N : NF H r) {Λ : Submodule (𝓞 K) V}
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) (hF : IsFrame N.F Λ N.aa) (hF' : IsFrame N.F' Λ N.aa)
    {𝔠 : Ideal (𝓞 K)} (hc : ∀ x ∈ 𝔠, ∃ y ∈ 𝔠, (y : K) = star (x : K)) (hT : ∀ x ∈ 𝔠, (N.T : 𝓞 K) ∣ x)
    (hD : ∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠,
      ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)),
        (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧
        (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K)) :
    𝔠 • dual H N.P0 ≤ N.P0 ∧ 𝔠 • N.P0 ≤ dual H N.P0 := by
  have a12 : ∀ a b, Absorbs N.𝔡 𝔠 (expo N (.inl a) + expo N (.inr (.inl b)))
      (H.B (vec N (.inl a)) (vec N (.inr (.inl b)))) := by
    intro a b
    by_cases ha : a.val < N.j
    · exact absorbs_pair N hint hF hF' hD a b.1 ha b.2
    · exact absorbs_zero (e_e'_high N a b.1 (not_lt.1 ha))
  have a14 : ∀ a b, Absorbs N.𝔡 𝔠 (expo N (.inl a) + expo N (.inr (.inr (.inr b))))
      (H.B (vec N (.inl a)) (vec N (.inr (.inr (.inr b))))) := by
    intro a b
    have := N.ist_e a b.1 b.2
    by_cases hab : a = b.1
    · rw [if_pos hab] at this
      exact absorbs_of_dvd (by simp [expo, hab]) 1 (fun _ _ => one_dvd _) (this.trans (by simp))
    · rw [if_neg hab] at this
      exact absorbs_zero this
  have hzz : H.B N.F.z N.F.z = -(N.T : K) := N.hT ▸ N.F.zz
  have hex : ∀ a : Fin r, a.val < N.j → ∃ b : Fin r, b.val < N.j ∧
      Formalism.MainNotions.S.Loc.ptEntryL N.w.blocks a b ≠ 0 ∧ ∀ a', Formalism.MainNotions.S.Loc.ptEntryL N.w.blocks a' b ≠ 0 → a' = a := by
    intro a ha
    obtain ⟨b, hb, h⟩ := exists_entry N.w.blocks a (by rw [N.w.size]; exact ha)
    rw [N.w.size] at hb
    exact ⟨⟨b, hb.trans_le N.j_le⟩, hb, h⟩
  refine monomial (vec N) (expo N) N.𝔡_ne N.𝔡_star (fun i k => ?_) (fun i => ?_) _ (P0_eq N)
  · show Absorbs N.𝔡 𝔠 _ _
    rcases i with a | a | a | a <;> rcases k with b | b | b | b
    · exact absorbs_zero (N.F.iso a b)
    · exact a12 a b
    · exact absorbs_zero (N.F.zperp a)
    · exact a14 a b
    · exact (a12 b a).star N.𝔡_ne N.𝔡_star hc (add_comm _ _)
    · exact absorbs_zero (N.F'.iso a b)
    · exact absorbs_zero (swap0 (z_e' N a))
    · exact absorbs_zero (N.ist_e' a b a.2 b.2)
    · exact absorbs_zero (swap0 (N.F.zperp b))
    · exact absorbs_zero (z_e' N b)
    · exact absorbs_of_dvd (by simp [expo]) (-(N.T : 𝓞 K)) (fun x hx => neg_dvd.2 (hT x hx)) (hzz.trans (by simp))
    · exact absorbs_zero (N.normalForm_dual_orthogonal_last b b.2)
    · exact (a14 b a).star N.𝔡_ne N.𝔡_star hc (add_comm _ _)
    · exact absorbs_zero (swap0 (N.ist_e' b a b.2 a.2))
    · exact absorbs_zero (swap0 (N.normalForm_dual_orthogonal_last a a.2))
    · exact absorbs_zero (N.ist_iso a b a.2 b.2)
  · rcases i with a | a | a | a
    · by_cases ha : a.val < N.j
      · obtain ⟨b, hb, h1, h2⟩ := hex a ha
        refine ⟨.inr (.inl ⟨b, hb⟩), ?_, ?_⟩
        · exact pair' N a b ha hb ▸ mul_ne_zero h1 (unit_ne _)
        · rintro (i | i | i | i) hi
          · by_cases hij : i.val < N.j
            · refine (pair' N i b hij hb).trans (mul_eq_zero_of_left ?_ _)
              by_contra h3
              exact hi (congrArg Sum.inl (Fin.ext (h2 _ h3)))
            · exact e_e'_high N i b (not_lt.1 hij)
          · exact N.F'.iso i b
          · exact z_e' N b
          · exact swap0 (N.ist_e' b i hb i.2)
      · have ha' := not_lt.1 ha
        refine ⟨.inr (.inr (.inr ⟨a, ha'⟩)), ?_, ?_⟩
        · exact (N.ist_e a a ha').trans_ne (by simp)
        · rintro (i | i | i | i) hi
          · exact (N.ist_e i a ha').trans (if_neg fun h => hi (congrArg Sum.inl h))
          · exact N.ist_e' i a i.2 ha'
          · exact N.normalForm_dual_orthogonal_last a ha'
          · exact N.ist_iso i a i.2 ha'
    · obtain ⟨b, hb, h1, h2⟩ := hex a a.2
      refine ⟨.inl b, fun h => ?_, ?_⟩
      · have := swap0 h
        rw [entry_symm] at h1
        exact (pair' N b a hb a.2 ▸ mul_ne_zero h1 (unit_ne _)) this
      · rintro (i | i | i | i) hi
        · exact N.F.iso i b
        · refine swap0 ((pair' N b i hb i.2).trans (mul_eq_zero_of_left ?_ _))
          by_contra h3
          rw [entry_symm] at h3
          exact hi (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (Fin.ext (h2 _ h3))))
        · exact swap0 (N.F.zperp b)
        · refine swap0 ((N.ist_e b i i.2).trans (if_neg fun h => ?_))
          have := i.2
          rw [← h] at this
          omega
    · refine ⟨.inr (.inr (.inl ())), ?_, ?_⟩
      · exact N.F.zz.trans_ne (neg_ne_zero.2 N.F.hT)
      · rintro (i | i | i | i) hi
        · exact N.F.zperp i
        · exact swap0 (z_e' N i)
        · exact absurd rfl hi
        · exact swap0 (N.normalForm_dual_orthogonal_last i i.2)
    · refine ⟨.inl a.1, fun h => ?_, ?_⟩
      · have := (N.ist_e a a a.2).symm.trans (swap0 h)
        simp at this
      · rintro (i | i | i | i) hi
        · exact N.F.iso i a
        · exact swap0 (e_e'_high N a i a.2)
        · exact swap0 (N.F.zperp a)
        · exact swap0 ((N.ist_e a i i.2).trans (if_neg fun h =>
            hi (congrArg (fun x => Sum.inr (Sum.inr (Sum.inr x))) (Subtype.ext h.symm))))
end GlobalTheory.DegCnt.Kill
