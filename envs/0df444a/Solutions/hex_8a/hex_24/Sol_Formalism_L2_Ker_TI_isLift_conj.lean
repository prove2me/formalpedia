-- Prove2me | solution 1 for Formalism.L2.Ker.TI.isLift_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:11:29.897796+00:00
-- url     : https://prove2.me/submissions/d3ac7662-5457-4891-8086-3be38e3782aa

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Theorems.hex_24.hex_c8.Thm_Formalism_L2_Ker_TI_mem_halfAO_equiv
import Theorems.hex_08.hex_ef.Thm_Formalism_L2_Ker_TI_mem_mulLat_equiv
import Theorems.hex_72.hex_4d.Thm_Formalism_L2_Ker_TI_mem_perO_gmap
import Theorems.hex_22.hex_5a.Thm_Formalism_L2_Ker_TI_mem_homAt_gmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace Formalism.L2.Ker.TI
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 X.E))) (γ : Sp X.E a ≃ₗ[X.E] Sp X.E a) (γ' : Sp X.E b ≃ₗ[X.E] Sp X.E b)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (c : ℕ) (x s' : HomE X.E a b)
    (h : A.IsLift S (gmap γ N) (gmap γ' N') c (conjH γ γ' x) s') : A.IsLift S N N' c x ((conjH γ γ').symm s') := by
  obtain ⟨⟨c', hc', hs⟩, hx⟩ := h
  refine ⟨⟨c', hc', (mem_halfAO_equiv (conjH γ γ') (mem_perO_gmap A.AA γ γ' N N') S c' s').1 hs⟩, ?_⟩
  have := (mem_mulLat_equiv (conjH γ γ') (mem_homAt_gmap S γ γ' N N') c _).1 hx
  rwa [map_sub, LinearEquiv.symm_apply_apply] at this
end Formalism.L2.Ker.TI
