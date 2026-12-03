-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.splitAtT_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:36.738249+00:00
-- url     : https://prove2.me/submissions/2d5d3d86-e228-42ee-a1b6-99bc4f692d45

import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Theorems.hex_2b.hex_97.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_two_ne_zero_odd_prime_field
import Theorems.hex_87.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_split_idempotent_of_square_root
import Theorems.hex_fa.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_forms_involution_eq_host_conj
import Theorems.hex_36.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_host_conj_involutive
import Theorems.hex_d5.hex_00.Thm_Formalism_BasicNotions_D7_T_ne_two
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f1.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_subgroup_prime_card_eq_top
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (A : AtTTied u) : SplitAtT A := by
  intro v
  obtain ⟨pb, hpb⟩ : ∃ pb : 𝓞 D.host.E, (pb : D.host.E) = D.host.conj (A.piU : D.host.E) :=
    ⟨⟨_, map_isIntegral_int D.host.conj (RingOfIntegers.isIntegral_coe A.piU)⟩, rfl⟩
  have hres_pb := A.res_conj v pb hpb
  obtain ⟨α, hαd⟩ : ∃ α : 𝓞 D.host.E, α = A.piU - pb := ⟨_, rfl⟩
  have hαE : (α : D.host.E) = (A.piU : D.host.E) - D.host.conj (A.piU : D.host.E) := by
    rw [hαd, ← hpb]
    rfl
  have hσα : sigD D (α : D.host.E) = -(α : D.host.E) := by
    rw [hαE, map_sub, forms_involution_eq_host_conj, forms_involution_eq_host_conj, host_conj_involutive]
    ring
  have hfix : (α : D.host.E) * α ∈ (algebraMap D.host.F D.host.E).range := by
    letI := D.host.cmStar
    rw [← D.sp.cm.fixed]
    have h1 : star (α : D.host.E) = -(α : D.host.E) := hσα
    rw [star_mul, h1]
    ring
  obtain ⟨a0, ha0⟩ := hfix
  have ha0i : IsIntegral ℤ a0 := by
    have h1 : IsIntegral ℤ (algebraMap D.host.F D.host.E a0) := by
      rw [ha0]
      exact RingOfIntegers.isIntegral_coe (α * α)
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ D.host.F D.host.E)
      (algebraMap D.host.F D.host.E).injective).1 h1
  obtain ⟨a, had⟩ : ∃ a : 𝓞 D.host.F, (a : D.host.F) = a0 := ⟨⟨a0, ha0i⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 D.host.F →+* (D.mem u).A.Fv v,
      ∀ x, ρ x = A.res v (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x) :=
    ⟨(A.res v).comp (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)), fun _ => rfl⟩
  have hmem : ∀ x : 𝓞 D.host.F, x ∈ (A.eV v).1.asIdeal ↔ ρ x = 0 := fun x => by
    rw [A.res_v v, hρ]
  have hT := (D.mem u).A.T_prime
  have hcard : Nat.card ((D.mem u).A.Fv v) = (D.mem u).A.T := by
    rw [Nat.card_eq_fintype_card, (D.mem u).A.card_Fv v]
  have hsurj : Function.Surjective ρ := by
    have htop := subgroup_prime_card_eq_top hT hcard (ρ : 𝓞 D.host.F →+ (D.mem u).A.Fv v).range ⟨1, map_one ρ⟩ one_ne_zero
    intro y
    have hy : y ∈ (ρ : 𝓞 D.host.F →+ (D.mem u).A.Fv v).range := by rw [htop]; exact AddSubgroup.mem_top y
    exact AddMonoidHom.mem_range.1 hy
  obtain ⟨b, hb⟩ := hsurj (A.res v α)
  have hresα : A.res v α = -(A.res v pb) := by
    rw [hαd, map_sub, A.res_pi v, zero_sub]
  have hαa : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a = α * α := by
    apply RingOfIntegers.ext
    show algebraMap D.host.F D.host.E (a : D.host.F) = (α : D.host.E) * α
    rw [had, ha0]
  have hbv : b ∉ (A.eV v).1.asIdeal := by
    rw [hmem, hb, hresα, neg_eq_zero]
    exact hres_pb
  have h2v : (2 : 𝓞 D.host.F) ∉ (A.eV v).1.asIdeal := by
    rw [hmem, map_ofNat]
    exact two_ne_zero_odd_prime_field hT hcard (D.T_ne_two u)
  have habv : b * b - a ∈ (A.eV v).1.asIdeal := by
    rw [hmem, map_sub, map_mul, hb, hρ, hαa, map_mul, sub_self]
  exact split_idempotent_of_square_root (sigD D) (A.eV v).1 α a b hσα (by rw [had, ha0]) habv hbv h2v
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
