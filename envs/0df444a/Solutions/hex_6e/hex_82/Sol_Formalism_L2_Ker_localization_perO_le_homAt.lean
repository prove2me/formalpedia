-- Prove2me | solution 1 for Formalism.L2.Ker.localization_perO_le_homAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:47.554506+00:00
-- url     : https://prove2.me/submissions/9a05817e-8e36-445e-952c-25b553d5293a

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
theorem _root_.solution (AA0 : Submodule (𝓞 E) E) (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b))
    {P : HeightOneSpectrum (𝓞 E)} (hAA : localization₂ P.asIdeal AA0 = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) {w : HomE E a b}
    (hw : w ∈ localization₂ P.asIdeal (perO AA0 N N')) : ∀ y ∈ localization₂ P.asIdeal N, w y ∈ localization₂ P.asIdeal N' := by
  have hper : ∀ w' ∈ perO AA0 N N', ∀ y ∈ localization₂ P.asIdeal N, w' y ∈ localization₂ P.asIdeal N' := by
    intro w' hw'
    induction hw' using Submodule.span_induction with
    | mem w' h =>
      obtain ⟨r, hr, x, hx, rfl⟩ := h
      rintro y ⟨t, ht, hty⟩
      have hr1 : r ∈ localization₂ P.asIdeal (1 : Submodule (𝓞 E) E) := hAA ▸ le_locP' AA0 P hr
      obtain ⟨v, hv, hvr⟩ := hr1
      obtain ⟨ρ, hρ⟩ := Submodule.mem_one.1 hvr
      refine ⟨v * t, Submonoid.mul_mem _ hv ht, ?_⟩
      have e : (v * t) • (r • x) y = ρ • x (t • y) := by
        rw [← algebraMap_smul E t y, map_smul, LinearMap.smul_apply, ← algebraMap_smul E ρ, hρ, ← algebraMap_smul E (v * t),
          Algebra.smul_def v r, smul_smul, smul_smul, map_mul]
        congr 1; ring
      rw [e]; exact N'.smul_mem ρ (hx _ hty)
    | zero => intro y _; exact Submodule.zero_mem _
    | add w₁ w₂ _ _ h1 h2 => intro y hy; exact Submodule.add_mem _ (h1 y hy) (h2 y hy)
    | smul r w₁ _ h1 => intro y hy; exact Submodule.smul_mem _ r (h1 y hy)
  obtain ⟨u, hu, huw⟩ := hw
  intro y hy
  obtain ⟨t, ht, h⟩ := hper _ huw y hy
  exact ⟨t * u, Submonoid.mul_mem _ ht hu, by rw [mul_smul]; exact h⟩
end Formalism.L2.Ker
