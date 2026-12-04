-- Prove2me | solution 1 for Formalism.IndefR.Cx.PrincipalLevelLattice.span_jEEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:20:18.741465+00:00
-- url     : https://prove2.me/submissions/ea785a44-d796-44ce-9d0d-91dcfd18318f

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_54.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelLattice
import Theorems.hex_97.hex_f3.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_jEEx_apply
import Theorems.hex_e1.hex_79.Thm_Formalism_IndefR_Cx_PrincipalLevelLattice_cpt_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Cx.PrincipalLevelLattice
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace Formalism.IndefR.Cx.PrincipalLevelLattice
theorem _root_.solution (h2 : X.H2 cr b) (σ : K →+* ℂ) :
    Submodule.span ℂ (Set.range (jEEx X cr b σ)) = X.EEl b := by
  rw [← h2.2.2]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [jEEx_apply]
    exact LinearMap.mem_range_self _ _
  · rw [LinearMap.range_eq_map, ← (Pi.basisFun ℂ (Fin ((lv (fc X.zs) b).dQ Bs.μ0))).span_eq, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Pi.single k 1, ?_⟩
    rw [jEEx_apply, cpt_single, Pi.basisFun_apply]
end Formalism.IndefR.Cx.PrincipalLevelLattice
