-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.place_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:20:09.571473+00:00
-- url     : https://prove2.me/submissions/f0d7f1bf-20ea-4f77-aa0a-67c51cd8f119

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_92.hex_cb.Thm_Formalism_HC_Frame_index_Psi
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_03.hex_b8.Thm_Formalism_L2_G_posG_apply
import Theorems.hex_65.hex_87.Thm_GlobalTheory_GO_PlWitt_exists_good
import Theorems.hex_5a.hex_d3.Thm_GlobalTheory_PlaceOrbit_cc_mul_cc
import Theorems.hex_a2.hex_b4.Thm_GlobalTheory_PlaceOrbit_cc_notMem
import Theorems.hex_53.hex_7d.Thm_GlobalTheory_PlaceOrbit_degree_eq
import Theorems.hex_50.hex_51.Thm_GlobalTheory_PlaceOrbit_exists_aut
import Theorems.hex_75.hex_3f.Thm_GlobalTheory_PlaceOrbit_fr_pow_apply
import Theorems.hex_ca.hex_84.Thm_GlobalTheory_PlaceOrbit_frob_eq_mul
import Theorems.hex_80.hex_76.Thm_GlobalTheory_PlaceOrbit_good_tw
import Theorems.hex_4a.hex_3d.Thm_GlobalTheory_PlaceOrbit_good_twF
import Theorems.hex_46.hex_52.Thm_GlobalTheory_PlaceOrbit_mem_plc_twF
import Theorems.hex_d5.hex_b7.Thm_GlobalTheory_PlaceOrbit_plc_eq_of_pow
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_PlaceOrbit_sigmaOf_mul
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_PlaceOrbit_sigmaOf_surj
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_PlaceOrbit_twF_cc_pow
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
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} {H : Host R} {p n : ℕ} [hp : Fact p.Prime] {h : R.MA}
variable (hun : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → Algebra.IsUnramifiedAt ℤ Q.asIdeal)
  (hfr : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → ∀ σ : H.E ≃ₐ[ℚ] H.E, IsArithFrobAt ℤ σ Q.asIdeal →
    σ = H.sigmaOf (c0, h))
  (h2 : 2 ≤ orderOf h) (he : Even (orderOf h))
variable {Q₀ : HeightOneSpectrum (𝓞 H.E)} {i : H.E →+* Qn p n} (hi : Good Q₀ i) (hn : n ≠ 0)
include hun hfr h2 he hi hn
theorem solution (w : HeightOneSpectrum (𝓞 H.F)) (hw : (p : 𝓞 H.F) ∈ w.asIdeal) :
    ∃ v : Fin (nOrb (zPsi R.toFrame h)), plc (twF H i (orbRep (zPsi R.toFrame h) v : R.Psi)) = w := by
  have := H.hostE_isGalois
  have := w.isPrime
  obtain ⟨⟨P, hP, hPl⟩⟩ : Nonempty (w.asIdeal.primesOver (𝓞 H.E)) := inferInstance
  have hpP : (p : 𝓞 H.E) ∈ P := by
    rw [hPl.over, Ideal.mem_comap, map_natCast] at hw
    exact hw
  let Q : HeightOneSpectrum (𝓞 H.E) := ⟨P, hP, fun e => by
    rw [e, Ideal.mem_bot] at hpP
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hpP)⟩
  have := hun Q hpP
  obtain ⟨m, j, hm, hj⟩ := exists_good Q hpP
  obtain rfl : m = n := (degree_eq hfr h2 he hj hm).trans (degree_eq hfr h2 he hi hn).symm
  obtain ⟨τ, hτ⟩ := exists_aut i j
  obtain ⟨g, rfl⟩ := sigmaOf_surj τ
  have hQ : plc (tw H i g) = Q := plc_eq_of_pow hj 0 fun x => (hτ x).symm
  have hwg : plc (twF H i g) = w := HeightOneSpectrum.ext (Ideal.ext fun x => by
    rw [mem_plc_twF, hQ, hPl.over]; rfl)
  obtain ⟨g₀, t, rfl⟩ : ∃ (g₀ : R.Psi) (t : ℕ), g = g₀ * R.cc ^ t := by
    by_cases hg : g ∈ R.Psi
    · exact ⟨⟨g, hg⟩, 0, by simp⟩
    · exact ⟨⟨g * R.cc, (Subgroup.mul_mem_iff_of_index_two R.toFrame.index_Psi).2 (iff_of_false hg (cc_notMem _))⟩, 1,
        by rw [pow_one, mul_assoc, cc_mul_cc, mul_one]⟩
  obtain ⟨⟨v, s⟩, rfl⟩ := (posG (zPsi R.toFrame h)).surjective g₀
  refine ⟨v, ?_⟩
  rw [← hwg, twF_cc_pow, ← twF_cc_pow i ((posG (zPsi R.toFrame h) ⟨v, s⟩ : R.Psi) : R.GG) s.val, posG_apply, Subgroup.coe_mul, Subgroup.coe_pow, mul_assoc, ← mul_pow,
    ← frob_eq_mul]
  refine (plc_eq_of_pow (good_twF hun hfr he hi hn _) s fun x => ?_).symm
  refine Eq.trans ?_ (fr_pow_apply hfr (good_tw hi _) s _).symm
  exact congrArg i (sigmaOf_mul _ _ _)
