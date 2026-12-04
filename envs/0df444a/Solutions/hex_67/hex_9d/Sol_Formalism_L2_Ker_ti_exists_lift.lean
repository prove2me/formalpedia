-- Prove2me | solution 1 for Formalism.L2.Ker.ti_exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:02:16.827157+00:00
-- url     : https://prove2.me/submissions/3d712e3a-d164-4ab5-84a3-79ca492230f0

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_27.hex_2c.Thm_Formalism_L2_Ker_homAt_le_locP_perO
import Theorems.hex_6e.hex_82.Thm_Formalism_L2_Ker_localization_perO_le_homAt
import Theorems.hex_14.hex_2a.Thm_Formalism_L2_Ker_ti_mul_of_inv
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_ec.hex_13.Thm_Formalism_L2_Ker_exists_lift
import Theorems.hex_e5.hex_e4.Thm_Formalism_L2_Ker_exists_smul_le
import Theorems.hex_ea.hex_ad.Thm_P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (AA : Submodule (𝓞 E) E) (S : Finset (HeightOneSpectrum (𝓞 E))) (N : Submodule (𝓞 E) (Sp E a))
    (N' : Submodule (𝓞 E) (Sp E b)) (hN : N.FG) (hN' : Submodule.span E (N' : Set (Sp E b)) = ⊤)
    (hA : ∀ P ∈ S, localization₂ P.asIdeal AA = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) {D : ℕ} (hD : 0 < D) {x : HomE E a b}
    (hx : x ∈ divLat D (homAt S N N')) :
    ∃ s, s ∈ halfAO S (perO AA N N') D ∧ s - x ∈ mulLat D (homAt S N N') := by
  rcases S.eq_empty_or_nonempty with hS | ⟨P0, hP0⟩
  · subst hS
    refine ⟨0, zero_mem _, ti_mul_of_inv hD _ ?_⟩
    show ∀ P ∈ (∅ : Finset (HeightOneSpectrum (𝓞 E))), _
    intro P hP
    exact absurd hP (Finset.notMem_empty P)
  · have h1 : (1 : E) ∈ localization₂ P0.asIdeal AA := by
      rw [hA P0 hP0]; exact le_locP' _ P0 (Submodule.mem_one.2 ⟨1, map_one _⟩)
    obtain ⟨v, hv, hv'⟩ := h1
    have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ P0.asIdeal.zero_mem)
    obtain ⟨ν, hν, hνx⟩ := exists_smul_le (N.map (x.restrictScalars (𝓞 E))) N' (hN.map _) hN'
    have hνO : ν • x ∈ homO N N' := fun y hy => hνx _ ⟨y, hy, rfl⟩
    have hM : (v * ν) • x ∈ perO AA N N' := by
      have e : (v * ν) • x = (v • (1 : E)) • (ν • x) := by rw [mul_smul, smul_assoc, one_smul]
      rw [e]; exact Submodule.subset_span ⟨_, hv', _, hνO, rfl⟩
    have hI : Ideal.span {v * ν} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hv0 hν
    have hn0 : 0 < Ideal.absNorm (Ideal.span {v * ν}) := Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0)
    obtain ⟨ρ, hρ⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {v * ν}))
    have hn : ((Ideal.absNorm (Ideal.span {v * ν}) : ℕ) : E) • x ∈ perO AA N N' := by
      have e : ((Ideal.absNorm (Ideal.span {v * ν}) : ℕ) : E) • x = ρ • ((v * ν) • x) := by
        rw [smul_smul, hρ, ← IsScalarTower.algebraMap_smul E ((Ideal.absNorm (Ideal.span {v * ν}) : ℕ) : 𝓞 E) x, map_natCast]
      rw [e]; exact Submodule.smul_mem _ ρ hM
    have hxP : ∀ P ∈ S, (D : E) • x ∈ localization₂ P.asIdeal (perO AA N N') := by
      intro P hP
      have h2 : (D : 𝓞 E) • x ∈ homAt S N N' := hx
      rw [← IsScalarTower.algebraMap_smul E (D : 𝓞 E) x, map_natCast] at h2
      exact homAt_le_locP_perO S AA N N' hN hP (hA P hP) h2
    obtain ⟨s, hs1, hs2⟩ := exists_lift S (perO AA N N') D _ hD hn0 hn hxP
    exact ⟨s, hs1, ti_mul_of_inv hD _ fun P hP => localization_perO_le_homAt AA N N' (hA P hP) (hs2 P hP)⟩
end Formalism.L2.Ker
