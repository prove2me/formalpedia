-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:22:09.805217+00:00
-- url     : https://prove2.me/submissions/7805b58a-9d15-4e35-abe4-6a8b2be0e24f

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_7f.hex_95.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_fitting
import Theorems.hex_b8.hex_9b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mem_G
import Theorems.hex_56.hex_c4.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mapsTo_G
import Theorems.hex_89.hex_27.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_finrank_le_of_nil
import Theorems.hex_75.hex_78.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_pow_finrank_kill
import Theorems.hex_14.hex_0c.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_finrank_G
import Theorems.hex_b2.hex_8f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_sum_finrank_le
import Theorems.hex_59.hex_de.Thm_PositivityTheory_Xgn_JordanBasis_exists_span_sup_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {k A W ι : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [FiniteDimensional k W]
    [Fintype ι] (t π : A) (r : ℕ)
    (hch : (Algebra.lsmul k k W t : Module.End k W).charpoly =
      (Algebra.lsmul k k A t : Module.End k A).charpoly ^ r)
    (hnil : IsNilpotent (π * t)) (χ : ι → (A →ₐ[k] k))
    (hinj : Function.Injective fun j => χ j t) (hne : ∀ j, χ j t ≠ 0)
    (hker : Module.finrank k (LinearMap.ker (Algebra.lsmul k k W π : Module.End k W)) ≤
      r * Fintype.card ι) (j : ι) :
    ∃ x : Fin r → W, (⊤ : Submodule A W) ≤
      Submodule.span A (Set.range x) ⊔ (RingHom.ker (χ j)) • (⊤ : Submodule A W) := by
  classical
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let G : ι → Submodule k W := fun i => Module.End.maxGenEigenspace (Algebra.lsmul k k W t) (χ i t)
  let f : ∀ i, Module.End k (G i) := fun i =>
    (Algebra.lsmul k k W π : Module.End k W).restrict (mapsTo_G t π (χ i t))
  have hf : ∀ i (m : ℕ) (v : G i), ((f i ^ m) v : W) = π ^ m • (v : W) := by
    intro i m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]
      rfl
  have hu : ∀ i, χ i (t - algebraMap k A (χ i t)) = 0 := by
    intro i; simp
  have hlow : ∀ i, r ≤ Module.finrank k (LinearMap.ker (f i)) := by
    intro i
    obtain ⟨ε, n, h1, h2⟩ := fitting (t - algebraMap k A (χ i t))
    have hεG : ε ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k A t) (χ i t) :=
      (mem_G _ _ _).2 ⟨n, h1⟩
    have hε0 : ε ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc⟩ := h2 1
      have := congrArg (χ i) hc
      rw [pow_one, map_mul, hu] at this
      simp at this
    set d := Module.finrank k (Module.End.maxGenEigenspace (Algebra.lsmul k k A t) (χ i t)) with hd
    have hdpos : 0 < d := by
      rw [hd, Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨ε, hεG⟩, fun h => hε0 (congrArg Subtype.val h)⟩
    have hk := pow_finrank_kill t π _ (hne i) hnil ε hεG
    have h0 : f i ^ d = 0 := by
      ext v
      obtain ⟨M, hM⟩ := (mem_G _ _ _).1 v.2
      obtain ⟨c, hc⟩ := h2 M
      have hv : ε • (v : W) = v := by
        have : (1 - ε) • (v : W) = 0 := by rw [hc, mul_smul, hM, smul_zero]
        rw [sub_smul, one_smul, sub_eq_zero] at this
        exact this.symm
      rw [hf, ← hv, ← mul_smul, hk, zero_smul]; rfl
    have h3 := finrank_le_of_nil (f i) d h0
    have h4 : Module.finrank k (G i) = r * d := finrank_G t r _ hch
    rw [h4] at h3
    exact Nat.le_of_mul_le_mul_right h3 hdpos
  let K : ι → Submodule k W := fun i => (LinearMap.ker (f i)).map (G i).subtype
  have hKG : ∀ i, K i ≤ G i := fun i => Submodule.map_subtype_le _ _
  have hKind : iSupIndep K :=
    (((Algebra.lsmul k k W t : Module.End k W).independent_maxGenEigenspace).comp hinj).mono hKG
  have hKL : ∀ i, K i ≤ LinearMap.ker (Algebra.lsmul k k W π : Module.End k W) := by
    rintro i _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hv)
  have hsum := (sum_finrank_le K hKind _ hKL).trans hker
  have hKr : ∀ i, Module.finrank k (K i) = Module.finrank k (LinearMap.ker (f i)) :=
    fun i => Submodule.finrank_map_subtype_eq _ _
  simp only [hKr] at hsum
  have hup : Module.finrank k (LinearMap.ker (f j)) ≤ r := by
    by_contra hlt
    have : ∑ _i : ι, r < ∑ i, Module.finrank k (LinearMap.ker (f i)) :=
      Finset.sum_lt_sum (fun i _ => hlow i) ⟨j, Finset.mem_univ _, not_le.1 hlt⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at this
    omega
  obtain ⟨x, hx⟩ := PositivityTheory.Xgn.JordanBasis.exists_span_sup_range (f j) r hup
  refine ⟨fun i => x i, fun w _ => ?_⟩
  obtain ⟨ε, n, h1, h2⟩ := fitting (t - algebraMap k A (χ j t))
  obtain ⟨c, hc⟩ := h2 1
  have hεw : ε • w ∈ G j := (mem_G _ _ _).2 ⟨n, by rw [← mul_smul, h1, zero_smul]⟩
  obtain ⟨a, ha, u, hau⟩ := hx ⟨ε • w, hεw⟩
  have hau' : ε • w = (a : W) + π • (u : W) := congrArg Subtype.val hau
  have hπ : π ∈ RingHom.ker (χ j) := by
    have := (hnil.map (χ j)).eq_zero
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (hne j)
  have h1ε : 1 - ε ∈ RingHom.ker (χ j) := by
    rw [RingHom.mem_ker, hc, pow_one, map_mul, hu, mul_zero]
  have hw : w = a + (π • (u : W) + (1 - ε) • w) := by
    rw [← add_assoc, ← hau', sub_smul, one_smul]; abel
  rw [hw]
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem _
    (Submodule.smul_mem_smul hπ Submodule.mem_top) (Submodule.smul_mem_smul h1ε Submodule.mem_top))
  clear hau hau' hw
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul c y _ hy => exact Submodule.smul_of_tower_mem _ c hy
end PositivityTheory.Xgn.KernelRankAlgebraic
