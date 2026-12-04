-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.measurableSet_Sx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:09.269502+00:00
-- url     : https://prove2.me/submissions/510b18ca-c47e-4f8b-9845-e5a869c2e219

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
theorem _root_.solution {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)} (h₁ : IsCO L₁) (h₂ : IsCO L₂)
    (B : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) : MeasurableSet (Sx L₁ L₂ B) := by
  have e : Sx L₁ L₂ B = (fun p : (Fin n → Fv F v ⊗[F] E) × (Fin n → Fv F v ⊗[F] E) => p.1 + B.mulVec p.2) ''
      ((L₁ : Set (Fin n → Fv F v ⊗[F] E)) ×ˢ (L₂ : Set (Fin n → Fv F v ⊗[F] E))) := by
    ext z
    constructor
    · rintro ⟨y, hy, y', hy', rfl⟩; exact ⟨(y, y'), ⟨hy, hy'⟩, rfl⟩
    · rintro ⟨⟨y, y'⟩, ⟨hy, hy'⟩, rfl⟩; exact ⟨y, hy, y', hy', rfl⟩
  rw [e]
  have hc : Continuous fun p : (Fin n → Fv F v ⊗[F] E) × (Fin n → Fv F v ⊗[F] E) => p.1 + B.mulVec p.2 :=
    continuous_fst.add (Continuous.matrix_mulVec continuous_const continuous_snd)
  exact ((h₁.2.prod h₂.2).image hc).isClosed.measurableSet
end PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
