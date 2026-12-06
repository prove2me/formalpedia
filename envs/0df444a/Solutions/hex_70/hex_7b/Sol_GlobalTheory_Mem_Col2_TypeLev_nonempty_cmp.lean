-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.nonempty_cmp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:03.722287+00:00
-- url     : https://prove2.me/submissions/9c2a2d4c-581e-4094-b882-a03c47da8a1e

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_ef.hex_fa.Thm_GlobalTheory_Mem_Col2_under_eq_iff
import Theorems.hex_ab.hex_3d.Thm_GlobalTheory_SplitResidue_exists_residue_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {R : Ranks} (H : Formalism.BasicNotions.Host R) (hc : CMData H.F H.E) {SG : Finset (HeightOneSpectrum (𝓞 H.E))}
    (hl : LevOk H SG ∅) (G : GLoc H.F H.E hc.sig H.g) (hne : H.g 0 ≠ H.g 1)
    (h1 : ∀ w ∈ SG, ∃ j, (H.g j : 𝓞 H.E) ∈ w.asIdeal)
    (h2 : ∀ j (w : HeightOneSpectrum (𝓞 H.E)), cO H.E (G.piG j) ∈ w.asIdeal → w ∈ SG) : Nonempty (Cmp G SG) := by
  classical
  have hu : ∀ w w' : SG, underPl H.F w.1 = underPl H.F w'.1 → w = w' := fun w w' e => by
    rcases (under_eq_iff H w'.1 w.1).1 e with h | h
    · exact Subtype.ext h
    · exact absurd (by simpa only [Finset.union_empty, ← h] using w.2) (hl.split w'.1 (by simpa only [Finset.union_empty] using w'.2))
  have hW : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 H.F)), (H.g j : 𝓞 H.F) ∈ v.asIdeal → ∃ w : SG, underPl H.F w.1 = v := by
    intro j v h
    have := v.isMaximal
    obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 H.E) v.asIdeal (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 H.F) (𝓞 H.E))).1 (FaithfulSMul.algebraMap_injective _ _)]; exact bot_le)
    let w : HeightOneSpectrum (𝓞 H.E) := ⟨P, hP.isPrime, fun h0 => v.ne_bot (by
      rw [← e, h0]; exact Ideal.comap_bot_of_injective (algebraMap (𝓞 H.F) (𝓞 H.E)) (FaithfulSMul.algebraMap_injective _ _))⟩
    have e' : underPl H.F w = v := HeightOneSpectrum.ext e
    have hg : (H.g j : 𝓞 H.E) ∈ w.asIdeal := by
      rw [← e, Ideal.mem_comap, map_natCast] at h
      exact h
    rcases hl.cover j w hg with h' | h'
    · exact ⟨⟨w, h'⟩, e'⟩
    · exact ⟨⟨_, h'⟩, ((under_eq_iff H w _).2 (Or.inr rfl)).trans e'⟩
  choose W hW using hW
  have hr := fun j v h => GlobalTheory.SplitResidue.exists_residue_equiv H.F H.E v (W j v h).1 (G.phi j v h) (cO H.E (G.piG j))
    (fun a => congrArg Prod.fst (G.sp_alg j v h a)) (G.sp_pi j v h)
    fun P hP hp => congrArg Subtype.val (hu ⟨P, h2 j P hp⟩ (W j v h) (hP.trans (hW j v h).symm))
  choose ρ e hρ he using hr
  refine ⟨⟨W, hW, fun j v h w hw => hu _ _ (hw.trans (hW j v h).symm), fun w => ?_, fun j j' v a b => ?_, ρ, e, hρ, he⟩⟩
  · obtain ⟨j, hj⟩ := h1 w.1 w.2
    exact ⟨j, Ideal.mem_comap.2 (by rwa [map_natCast])⟩
  · by_contra hjj
    have hne' : H.g j ≠ H.g j' := by
      fin_cases j <;> fin_cases j'
      exacts [absurd rfl hjj, hne, hne.symm, absurd rfl hjj]
    obtain ⟨x, y, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (H.g_prime j) (H.g_prime j')).2 hne')).map
      (Int.castRingHom (𝓞 H.F))
    refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by simpa using a)) (Ideal.mul_mem_left _ _ (by simpa using b))
