-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeDualFrame.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:08.198378+00:00
-- url     : https://prove2.me/submissions/3772b195-c00b-411c-a2bd-2172796a33a3

import Mathlib
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_33.hex_9c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeDualFrameExists
import Theorems.hex_c3.hex_66.Thm_PositivityTheory_Xgn_HodgeDualFrame_mem_dotDual
import Theorems.hex_bb.hex_40.Thm_PositivityTheory_Xgn_HodgeDualFrame_exists_unif
import Theorems.hex_7a.hex_59.Thm_PositivityTheory_Xgn_HodgeDualFrame_exists_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeDualFrame
namespace PositivityTheory.Xgn.HodgeDualFrame
theorem _root_.solution {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] (R : Subalgebra O Ω) {r : ℕ}
    (L : AddSubgroup (Fin r → Ω)) {m : ℕ} (s : Fin m → Fin r → Ω) (hs : ∀ k, s k ∈ L)
    (hgen : ∀ e ∈ L, ∃ a : Fin m → Ω, (∀ k, a k ∈ R) ∧ e = ∑ k, a k • s k)
    {f : Ω} (hf : f ∈ R) (b : Fin r → Fin r → Ω)
    (hli : LinearIndependent Ω b) (hsp : Submodule.span Ω (Set.range b) = ⊤)
    (hfr : ∀ e : Fin r → Ω, (∃ n : ℕ, f ^ n • e ∈ L) ↔
      ∃ a : Fin r → Ω, (∀ q, ∃ n : ℕ, f ^ n * a q ∈ R) ∧ e = ∑ q, a q • b q) :
    ∃ d : Fin r → Fin r → Ω, LinearIndependent Ω d ∧
      Submodule.span Ω (Set.range d) = ⊤ ∧ ∀ e : Fin r → Ω,
        ((∃ n : ℕ, f ^ n • e ∈ dotDual R L) ↔
          ∃ a : Fin r → Ω, (∀ q, ∃ n : ℕ, f ^ n * a q ∈ R) ∧ e = ∑ q, a q • d q) := by
  classical
  obtain ⟨d, hd1, hd2⟩ := exists_dual b hli hsp
  have hδ : ∀ p q, b p ⬝ᵥ d q = if p = q then 1 else 0 := by
    intro p q
    have h := hd1 (Pi.single p 1) q
    have hs : (∑ p', (Pi.single p (1 : Ω) : Fin r → Ω) p' • b p') = b p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'
        simp [Pi.single_eq_of_ne hp']
      · simp
    rw [hs] at h
    rw [h]
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq, Pi.single_eq_of_ne (Ne.symm hpq)]
  have hcoord : ∀ (a : Fin r → Ω) q, b q ⬝ᵥ (∑ p, a p • d p) = a q := by
    intro a q
    rw [dotProduct_sum]
    simp_rw [dotProduct_smul, hδ]
    simp
  have hli' : LinearIndependent Ω d := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have h := hcoord g q
    rw [hg, dotProduct_zero] at h
    exact h.symm
  have hsp' : Submodule.span Ω (Set.range d) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    rw [hd2 e]
    exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))
  choose c hc hce using fun k => (hfr (s k)).mp ⟨0, by simpa using hs k⟩
  refine ⟨d, hli', hsp', fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun q => b q ⬝ᵥ e, fun q => ?_, hd2 e⟩
    have hbq : ∃ N : ℕ, f ^ N • b q ∈ L := by
      apply (hfr (b q)).mpr
      refine ⟨Pi.single q 1, fun p => ⟨0, ?_⟩, ?_⟩
      · by_cases hpq : p = q
        · subst hpq
          simp
        · simp [Pi.single_eq_of_ne hpq]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro p _ hp
          simp [Pi.single_eq_of_ne hp]
        · simp
    obtain ⟨N, hN⟩ := hbq
    refine ⟨N + n, ?_⟩
    have h := (mem_dotDual R L _).mp hn _ hN
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    show f ^ (N + n) * (b q ⬝ᵥ e) ∈ R
    rw [pow_add, mul_assoc]
    exact h
  · rintro ⟨a, ha, rfl⟩
    have hsk : ∀ k, s k ⬝ᵥ (∑ p, a p • d p) = ∑ p, c k p * a p := by
      intro k
      rw [hce k, sum_dotProduct]
      simp_rw [smul_dotProduct, hcoord, smul_eq_mul]
    have hk : ∀ k, ∃ n : ℕ, f ^ n * (s k ⬝ᵥ (∑ p, a p • d p)) ∈ R := by
      intro k
      obtain ⟨n, hn⟩ := exists_unif hf (fun p => c k p * a p) (fun p => by
        obtain ⟨n1, h1⟩ := hc k p
        obtain ⟨n2, h2⟩ := ha p
        refine ⟨n1 + n2, ?_⟩
        have hm : f ^ (n1 + n2) * (c k p * a p) = (f ^ n1 * c k p) * (f ^ n2 * a p) := by ring
        rw [hm]
        exact R.mul_mem h1 h2)
      refine ⟨n, ?_⟩
      rw [hsk k, Finset.mul_sum]
      exact sum_mem (fun p _ => hn p)
    obtain ⟨N, hN⟩ := exists_unif hf (fun k => s k ⬝ᵥ (∑ p, a p • d p)) hk
    refine ⟨N, (mem_dotDual R L _).mpr fun l hl => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hgen l hl
    rw [sum_dotProduct]
    refine sum_mem (fun k _ => ?_)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact R.mul_mem (hg k) (hN k)
end PositivityTheory.Xgn.HodgeDualFrame
