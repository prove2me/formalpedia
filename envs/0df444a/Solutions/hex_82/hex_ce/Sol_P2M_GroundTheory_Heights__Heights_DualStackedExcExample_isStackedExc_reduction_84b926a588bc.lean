-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcExample_isStackedExc_reduction_84b926a588bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:32.684427+00:00
-- url     : https://prove2.me/submissions/270aed30-a3bf-4462-bfda-48a855ded69f

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Theorems.hex_bd.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed
import Theorems.hex_6b.hex_14.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcExample
open DualTopSimpleSubExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcExample
theorem _root_.solution {T : Type} [Fintype T] [DecidableEq T] [Subsingleton T] (t₀ : T)
    {F' : HermLattice ℚ 1} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (ha : a t₀ ≠ 0) (q : ℕ)
    [Fact q.Prime] (hdvd : (q : ℤ) ∣ a t₀) :
    IsStackedExc b' a (RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod q)) :
      MRing (stackedBlocks T) →+* MvPolynomial (Σ k, stackedBlocks T k) (ZMod q))) := by
  set E := RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod q)) :
      MRing (stackedBlocks T) →+* MvPolynomial (Σ k, stackedBlocks T k) (ZMod q)) with hE_def
  have hΓ : stackedGraph b' a = ⊥ := by
    rw [stackedGraph, dualIdeal_eq_bot t₀ b']
    exact graphIdeal_bot t₀ a ha
  have hX : ∀ p, (X p : MRing (stackedBlocks T)) ∉ E := fun p h =>
    X_ne_zero (R := ZMod q) p (by simp only [hE_def, RingHom.mem_ker, map_X] at h; exact h)
  have hEprime : E.IsPrime := RingHom.ker_isPrime _
  have hbase : stackedBase b' a ≤ E := by
    rw [stackedBase, hΓ, bot_sup_eq, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    obtain rfl : t = t₀ := Subsingleton.elim _ _
    show _ ∈ RingHom.ker _
    have h0 : (Int.castRingHom (ZMod q)) (a t) = 0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [RingHom.mem_ker, map_mul, map_C, h0, C_0, zero_mul]
  refine ⟨⟨⟨hEprime, hbase⟩, fun Q ⟨hQ, hQb⟩ hQE => ?_⟩, fun k => ?_⟩
  · have hu : C (a t₀) * graphFirst t₀ ∈ Q :=
      hQb (Ideal.mem_sup_right (Ideal.subset_span ⟨t₀, rfl⟩))
    have hCa : (C (a t₀) : MRing (stackedBlocks T)) ∈ Q :=
      (hQ.mem_or_mem hu).resolve_right fun h => hX _ (hQE h)
    have hcomQ : (Q.comap (C : ℤ →+* MRing (stackedBlocks T))).IsMaximal := by
      refine Ideal.IsPrime.isMaximal (Ideal.IsPrime.comap _) fun hb => ha ?_
      have h1 : a t₀ ∈ Q.comap (C : ℤ →+* MRing (stackedBlocks T)) := hCa
      rw [hb] at h1
      exact h1
    have hne : E.comap (C : ℤ →+* MRing (stackedBlocks T)) ≠ ⊤ := fun h => by
      have h1 : (1 : ℤ) ∈ E.comap (C : ℤ →+* MRing (stackedBlocks T)) := h ▸ Submodule.mem_top
      exact hEprime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h1))
    have hq : (q : ℤ) ∈ Q.comap (C : ℤ →+* MRing (stackedBlocks T)) := by
      rw [hcomQ.eq_of_le hne (Ideal.comap_mono hQE)]
      simp [hE_def, RingHom.mem_ker, Ideal.mem_comap]
    rw [hE_def, MvPolynomial.ker_map, Ideal.map_le_iff_le_comap, ZMod.ker_intCastRingHom, Ideal.span_le,
      Set.singleton_subset_iff]
    exact hq
  · rcases k with ⟨⟩ | ⟨⟩
    · exact ⟨t₀, hX _⟩
    · exact ⟨t₀, hX _⟩
end GroundTheory.Heights₂.Heights.DualStackedExcExample
