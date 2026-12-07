-- Prove2me | solution 1 for PositivityTheory.ThKH.Locrep.act_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:23.265631+00:00
-- url     : https://prove2.me/submissions/d1bc71e4-a1e9-4320-bd6a-1a0a280d630e

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Definitions.hex_b7.hex_42.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LinearIndependentOfNotMem
import Definitions.hex_4a.hex_f9.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_ExistsSmallSubgroups
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Theorems.hex_d1.hex_68.Thm_PositivityTheory_ThKH_Locrep_idem_smul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
namespace PositivityTheory.ThKH.Locrep
theorem _root_.solution {X : Spc F E n} {W : Spc F E d} {v : Pl F} {g : UA σ X.J} (hg : g ∈ UAt σ X (evFin F v))
    {h : UA σ W.J} (hh : h ∈ UAt σ W (evFin F v)) {u : Matrix (Fin n) (Fin d) (AE F E)}
    (hu : atPlace v (1 : Fv F v) • u = 0) : mat g * u * (mat h)ᵀ = u := by
  have e1 : mat g * u = u := by
    have : (mat g - 1) * u = 0 := by
      rw [← idem_smul hg, Matrix.smul_mul, ← Matrix.mul_smul, hu, Matrix.mul_zero]
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  have : u * (mat h - 1)ᵀ = 0 := by
    rw [← idem_smul hh, Matrix.transpose_smul, Matrix.mul_smul, ← Matrix.smul_mul, hu, Matrix.zero_mul]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
  rw [e1, this]
end PositivityTheory.ThKH.Locrep
