-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_gUp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:42.576339+00:00
-- url     : https://prove2.me/submissions/5a5e42fe-5446-4344-beb6-315a8312c590

import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Definitions.hex_48.hex_29.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TypeIIDown
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Theorems.hex_dc.hex_42.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_smul_psi_gUp
import Theorems.hex_73.hex_70.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_mem_colSpan
import Theorems.hex_7a.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_apply
import Theorems.hex_22.hex_02.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_eq_zero
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
private theorem psi_injective_of_isUnit_det (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) :
    Function.Injective (psi (W := W) g) := by
  intro a b hab
  rw [psi_apply, psi_apply] at hab
  have hinj : Function.Injective g.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det g).mpr hg)
  funext c
  exact IsFractionRing.injective W Qq (congrFun (hinj hab) c)
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
  [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution {p : ℕ} (h : Res (p : W) F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    (w : Fin n → W) : psi (gUp p g) w ∈ colSpan W g ↔ red F n w = 0 := by
  constructor
  · intro hm
    obtain ⟨y, hy⟩ := (mem_colSpan (W := W) g _).1 hm
    refine (red_eq_zero h w).2 ⟨y, psi_injective_of_isUnit_det g hg ?_⟩
    rw [map_smul, ← smul_psi_gUp h g w, hy, ← psi_apply]
  · intro h0
    obtain ⟨w', rfl⟩ := (red_eq_zero h w).1 h0
    rw [map_smul, smul_psi_gUp h]
    exact (mem_colSpan (W := W) g _).2 ⟨w', psi_apply g w'⟩
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
