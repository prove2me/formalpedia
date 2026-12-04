-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.conv_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:56:47.09893+00:00
-- url     : https://prove2.me/submissions/61e8e030-c605-4524-8527-9586923c3bd8

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_b5.hex_32.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountWaLat
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_bc_mulVec
import Theorems.hex_86.hex_56.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_locIff
import Theorems.hex_4d.hex_fa.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_mem_gmap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds
import Theorems.hex_33.hex_ec.Thm_Formalism_UG_P_hermitian_lattice_correspondence_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (hWA : WeakApprox1) [StarRing E] (σ : E →ₐ[F] E)
    (hσ : (σ : E →+* E) = starRingEnd E)
    (hfix : ∀ e, σ e = e → ∃ a : F, algebraMap F E a = e) (hθ : ∃ θ, σ θ ≠ θ)
    (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E) (J : Matrix n n E) (hJ : J = gram h)
    (hherm : IsHerm (σ : E →+* E) J) (hdet : IsUnit J.det)
    (Λ : Submodule (𝓞 E) (n → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤)
    (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (hg : g ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)) :
    globLat g Λ ∈ Formalism.HermitianLatticesTheory.genus h Λ := by
  refine ⟨global_lattice_isLattice_holds F E n Λ hfin hspan g, fun p hp => ?_⟩
  have := hp.isPrime
  have hpne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField E)
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpne
  have hne : p.comap (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem ha0 hap (Algebra.IsIntegral.isIntegral a)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p.comap (algebraMap (𝓞 F) (𝓞 E)), Ideal.comap_isPrime _ _, hne⟩
  have hstar : ∀ e, σ e = star e := fun e => congrArg (fun f : E →+* E => f e) hσ
  have hinv : ∀ e, σ (σ e) = e := fun e => by rw [hstar, hstar, star_star]
  obtain ⟨γ, hγ, hk⟩ := hWA F E n σ J hinv hθ hherm hdet Λ hfin hspan v _
    (afsplit_bc_mem σ J v g hg)
  refine ⟨glEquiv γ, ?_, ?_⟩
  · rw [← hermitian_lattice_correspondence_holds E n h γ, ← hJ, ← hσ]
    exact hγ
  · ext x
    rw [conv_locIff σ hσ hfix Λ hfin hspan g p v rfl x, conv_mem_gmap]
    have h1 := conv_locIff σ hσ hfix Λ hfin hspan 1 p v rfl (((γ⁻¹ : GL n E) : Matrix n n E) *ᵥ x)
    rw [global_lattice_one_holds F E n Λ hfin hspan, map_one, inv_one, Units.val_one, one_mulVec] at h1
    rw [h1, (inv_mem hk) _, _root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec,
      conv_bc_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec]
end Formalism.MainNotions.Gaps.CC.Surj
