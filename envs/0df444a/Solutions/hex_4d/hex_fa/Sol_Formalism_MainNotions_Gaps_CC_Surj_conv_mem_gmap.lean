-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.conv_mem_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:35:20.819007+00:00
-- url     : https://prove2.me/submissions/b2992306-0f99-41f4-b64e-8d2e7255a52e

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_b5.hex_32.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountWaLat
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_3d.hex_e0.Thm_P2M_Formalism_UG_P_glEquiv_apply__d9aedd7a5d31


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
theorem _root_.solution {R : Type} [CommRing R] [Algebra R E] (γ : GL n E)
    (L : Submodule R (n → E)) (x : n → E) :
    x ∈ Formalism.HermitianLatticesTheory.gmap (glEquiv γ) L ↔ ((γ⁻¹ : GL n E) : Matrix n n E) *ᵥ x ∈ L := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show ((γ⁻¹ : GL n E) : Matrix n n E) *ᵥ (glEquiv γ y) ∈ L
    rw [glEquiv_apply', mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact hy
  · intro hy
    refine ⟨_, hy, ?_⟩
    show glEquiv γ _ = x
    rw [glEquiv_apply', mulVec_mulVec, Units.mul_inv, one_mulVec]
end Formalism.MainNotions.Gaps.CC.Surj
