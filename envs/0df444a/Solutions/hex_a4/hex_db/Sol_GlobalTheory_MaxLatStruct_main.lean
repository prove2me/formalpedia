-- Prove2me | solution 1 for GlobalTheory.MaxLatStruct.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:22:23.699225+00:00
-- url     : https://prove2.me/submissions/ee27f330-0a1c-4db7-bf61-224e4be5b628

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_91.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeLocalStructureDiscriminan
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_MaxLatStruct_tors_line
import Theorems.hex_33.hex_9a.Thm_GlobalTheory_MaxLatStruct_colon_ne_bot
import Theorems.hex_b5.hex_13.Thm_GlobalTheory_MaxLatStruct_exists_tors
import Theorems.hex_60.hex_1b.Thm_GlobalTheory_MaxLatStruct_conj_mem
import Theorems.hex_e5.hex_c7.Thm_GlobalTheory_MaxLatStruct_bad_iff
import Theorems.hex_0c.hex_86.Thm_GlobalTheory_MaxLatStruct_colon_eq_prod
import Theorems.hex_07.hex_ec.Thm_GlobalTheory_MaxLatStruct_cyclic
import Theorems.hex_3d.hex_87.Thm_GlobalTheory_MaxLatStruct_local_vec
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_MaxLatStruct_star_int
import Theorems.hex_4a.hex_b5.Thm_GlobalTheory_MaxLatStruct_inert_facts
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.MaxLatStruct
namespace GlobalTheory.MaxLatStruct
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ M : Submodule (𝓞 K) V, IsMaxLat h M → (badP h M).Finite ∧ discN h M = ∏ᶠ P ∈ badP h M, Ideal.absNorm P ∧ Nonempty ((↥(dual h M) ⧸ M.comap (dual h M).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ ∏ᶠ P ∈ badP h M, P)) ∧ ∀ P ∈ badP h M, conjIdeal (K := K) P = P ∧ 2 ≤ qIn P ∧ Ideal.absNorm P = qIn P ^ 2 ∧ ∃ x ∈ M, (∃ a : 𝓞 K, (a : K) = h x x ∧ a ∈ P ∧ a ∉ P ^ 2) ∧ ∀ y ∈ loc (K := K) P (dual h M), ∃ c ∈ locR (K := K) P, y - (c * (h x x)⁻¹) • x ∈ loc (K := K) P M := by
  intro K V _ _ _ _ _ _ _ _ h hK hs hnd M hM
  obtain ⟨σ, hσ⟩ := star_int (K := K)
  have hstar : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) :=
    fun r => ⟨σ r, hσ r⟩
  have hJ : M.colon (dual h M : Set V) ≠ ⊥ :=
    colon_ne_bot (K := K) (dualLattice (𝓞 K) K V h hs hnd hstar M hM.1.1).1.fg hM.1.1.span_eq_top
  have hbad := bad_iff hσ hs hM hJ
  have hfin : (badP h M).Finite := by
    refine (UniqueFactorizationMonoid.normalizedFactors (M.colon (dual h M : Set V))).toFinset.finite_toSet.subset
      fun P hP => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ]
    exact ⟨((hbad P).1 hP).1.isPrime, ((hbad P).1 hP).2⟩
  have hT : ∀ P, P ∈ hfin.toFinset ↔ P.IsMaximal ∧ M.colon (dual h M : Set V) ≤ P := fun P => by
    rw [Set.Finite.mem_toFinset, hbad]
  have hprod := colon_eq_prod hσ hs hM hJ _ hT
  have hloc : ∀ P ∈ badP h M, (∀ r, σ r ∈ P ↔ r ∈ P) ∧ (∃ π ∈ P, π ∉ P ^ 2) ∧
      ∃ y ∈ dual h M, (∀ p ∈ P, p • y ∈ M) ∧ y ∉ M ∧
        ∀ z ∈ dual h M, ∃ s ∉ P, ∃ c : 𝓞 K, s • z - c • y ∈ M := by
    intro P hP
    obtain ⟨hP, hle⟩ := (hbad P).1 hP
    obtain ⟨⟨y, hy1, hy2, hy3⟩, hin, s, hs1, hs2⟩ := exists_tors hσ hs hM hJ hP hle
    have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)
    obtain ⟨π, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP0 hP.ne_top 1
    rw [pow_one] at h1
    exact ⟨hin, ⟨π, h1, h2⟩, y, hy1, hy2, hy3, fun z hz => ⟨s, hs1,
      tors_line hσ hs hM hP h1 h2 (inert_facts hK hσ hP hin).2 hy1 hy2 hy3 (Submodule.smul_mem _ s hz)
        (hs2 z hz)⟩⟩
  obtain ⟨e⟩ := cyclic (h := h) (M := M) _ hT fun P hP => by
    obtain ⟨-, -, y, hy1, hy2, -, hy4⟩ := hloc P (hfin.mem_toFinset.1 hP)
    exact ⟨y, hy1, hy2, hy4⟩
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin]
  refine ⟨hfin, ?_, ?_, fun P hP => ?_⟩
  · rw [← map_prod, ← hprod, Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_congr e.toEquiv]
    rfl
  · rw [← hprod]; exact ⟨e⟩
  · obtain ⟨hin, ⟨π, h1, h2⟩, y, hy1, hy2, hy3, hy4⟩ := hloc P hP
    have hPm := ((hbad P).1 hP).1
    exact ⟨Ideal.ext fun r => (conj_mem hσ P r).trans (hin r), (inert_facts hK hσ hPm hin).1.1,
      (inert_facts hK hσ hPm hin).1.2, local_vec hσ hs hM hPm hin h1 h2 hy1 hy2 hy3 hy4⟩
end GlobalTheory.MaxLatStruct
