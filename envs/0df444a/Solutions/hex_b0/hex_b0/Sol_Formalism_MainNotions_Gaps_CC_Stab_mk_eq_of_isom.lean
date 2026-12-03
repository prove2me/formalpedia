-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Stab.mk_eq_of_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:20.644245+00:00
-- url     : https://prove2.me/submissions/2d8473f4-943b-4911-a61f-5cdded3b8f58

import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_40.hex_22.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralClass
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_8a.hex_46.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStab
import Theorems.hex_18.hex_3f.Thm_Formalism_UG_P_class_injective_of_span_recovery
import Theorems.hex_63.hex_17.Thm_Formalism_UG_P_global_lattice_equiv_holds
import Theorems.hex_74.hex_fe.Thm_Formalism_UG_P_hermitian_correspondence_surjective_holds
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Stab
open Formalism.UG Formalism.UG.CS
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable [StarRing E] (σ : E →ₐ[F] E) (hσ : ∀ e, σ e = star e)
  (h : (n → E) →ₗ⋆[E] (n → E) →ₗ[E] E)
include hσ
namespace Formalism.MainNotions.Gaps.CC.Stab
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E)) (hΛ : Submodule.IsLattice E Λ)
    (g g' : UPts σ (Formalism.UG.gram h) (FiniteAdeleRing (𝓞 F) F)) (u : (n → E) ≃ₗ[E] (n → E))
    (hu : u ∈ Formalism.HermitianLatticesTheory.isom h)
    (hM : Formalism.HermitianLatticesTheory.gmap u (globLat (g' : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) =
      globLat (g : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) Λ) :
    DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g =
      DoubleCoset.mk (GamA σ (Formalism.UG.gram h)) (KA σ (Formalism.UG.gram h) Λ) g' := by
  obtain ⟨γ, rfl⟩ := Formalism.UG.P.hermitian_correspondence_surjective_holds E n h u hu
  exact Formalism.UG.P.class_injective_of_span_recovery (Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds)
    Formalism.UG.P.global_lattice_equiv_holds F E n σ (Formalism.UG.gram h) Λ (Module.Finite.iff_fg.2 hΛ.fg) hΛ.span_eq_top g g' γ
    ((mem_UJ_iff σ hσ h γ).2 hu) hM.symm
end Formalism.MainNotions.Gaps.CC.Stab
