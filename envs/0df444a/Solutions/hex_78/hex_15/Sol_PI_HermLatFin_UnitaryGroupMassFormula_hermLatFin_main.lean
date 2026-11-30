-- Prove2me | solution 1 for PI.HermLatFin.UnitaryGroupMassFormula.hermLatFin_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T09:57:00.197749+00:00
-- url     : https://prove2.me/submissions/bd39c87a-09cd-43f5-9646-9fa9a824a735

import Definitions.hex_a5.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianLatticeFiniteness_HformTracePos
import Definitions.hex_d0.hex_0e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ClassSetAssembly
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
import Definitions.hex_80.hex_3a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_TraceReal
import Definitions.hex_a3.hex_5a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ShortVectors
import Definitions.hex_c6.hex_df.Def_Formalism_HermitianLattices_HermitianLatticesProofs_FinIntermediate
import Definitions.hex_b3.hex_4a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomOfTrace
import Definitions.hex_58.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianLatticeFiniteness_HermLatFinMain
import Theorems.hex_12.hex_df.Thm_PI_HermLatFin_UnitaryGroupMassFormula_covol_le
import Theorems.hex_18.hex_2c.Thm_Formalism_FN_LowerVolumeBound_covol_le
import Theorems.hex_6c.hex_2f.Thm_Formalism_HermitianLatticesTheory_classSetFinite_core
import Theorems.hex_7b.hex_4c.Thm_Formalism_HermitianLatticesTheory_finIntermediate
import Theorems.hex_b5.hex_3b.Thm_Formalism_HermitianLatticesTheory_isomOfTrace
import Theorems.hex_98.hex_04.Thm_Formalism_HermitianLatticesTheory_shortVectors
import Theorems.hex_4f.hex_a6.Thm_Formalism_HermitianLatticesTheory_traceReal
import Theorems.hex_d7.hex_9e.Thm_PI_HermLatFin_UnitaryGroupMassFormula_herm_hermitian
import Theorems.hex_93.hex_86.Thm_PI_HermLatFin_UnitaryGroupMassFormula_hform_eq_herm
import Theorems.hex_d5.hex_fb.Thm_PI_HermLatFin_UnitaryGroupMassFormula_hform_isSymm
import Theorems.hex_df.hex_66.Thm_PI_HermLatFin_UnitaryGroupMassFormula_hform_trace_pos
import Theorems.hex_44.hex_05.Thm_PI_HermLatFin_UnitaryGroupMassFormula_isUJ_of_isom
import Theorems.hex_f6.hex_4b.Thm_PI_HermLatFin_UnitaryGroupMassFormula_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
noncomputable section
open PI PI.HermLatFin PI.HermLatFin.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E]
namespace PI.HermLatFin.UnitaryGroupMassFormula
theorem _root_.solution : HermLatFin := by
  intro E _ _ n σ J T hσ hJ hT
  classical
  letI : StarRing E := starOf σ (sigma_invol σ hσ)
  have hst : ∀ a : E, star a = σ a := fun _ => rfl
  have hJs : ∀ i j, star (J i j) = J j i := fun i j => herm_hermitian σ hσ J hJ i j
  have hs := hform_isSymm J hJs
  have hpos : ∀ x : Fin n → E, x ≠ 0 → 0 < Algebra.trace ℚ E (hform J x x) :=
    hform_trace_pos σ hst hσ J hJ
  obtain ⟨N, ι, hι, hmul, hlat⟩ := Formalism.HermitianLatticesTheory.traceReal E (Fin n → E) (hform J) hs hpos
  obtain ⟨s, -, hsall⟩ := Formalism.HermitianLatticesTheory.classSetFinite_core Formalism.HermitianLatticesTheory.shortVectors
    Formalism.HermitianLatticesTheory.finIntermediate Formalism.HermitianLatticesTheory.isomOfTrace (hform J) hpos N ι hι hmul 1 one_pos _
    {L | admitted σ J T L}
    (fun M hM x hx y hy => by
      rw [Nat.cast_one, one_mul, hform_eq_herm σ hst]
      exact Submodule.mem_one.mpr ⟨⟨_, hM.2.1 x hx y hy⟩, rfl⟩)
    (fun M hM => hlat M ⟨hM.1.1, hM.1.2⟩)
    (fun M hM _ _ => covol_le σ hst J T N ι hι M hM hT)
  refine ⟨(s : Set _), s.finite_toSet, fun L hL => ?_⟩
  obtain ⟨N', hN', g, hg, hgN⟩ := hsall L hL
  refine ⟨N', hN', LinearMap.toMatrix' (g : (Fin n → E) →ₗ[E] (Fin n → E)),
    isUJ_of_isom σ hst J _ (fun x y => hg x y), ?_⟩
  rw [← hgN, Formalism.HermitianLatticesTheory.gmap, Submodule.map_coe]
  congr 1
  funext x
  exact LinearMap.toMatrix'_mulVec _ x
end PI.HermLatFin.UnitaryGroupMassFormula
