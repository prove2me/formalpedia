-- Prove2me | solution 1 for GlobalTheory.ThK.MidJacCell.surjective_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:57.251042+00:00
-- url     : https://prove2.me/submissions/80f5f68a-993d-4325-b87a-1d59589d5279

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_6f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientTwistFiltration
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindexStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExists
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJacCell
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThK.MidJacCell
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G V} {ρ : Representation ℂ G W} (hρ : ρ.IsIrreducible) (F : σ.IntertwiningMap ρ)
    (hF : F ≠ 0) : Function.Surjective F := by
  let R : Subrepresentation ρ := ⟨LinearMap.range F.toLinearMap, by
    rintro g _ ⟨v, rfl⟩
    exact ⟨σ g v, F.isIntertwining _ _ g v⟩⟩
  rcases eq_bot_or_eq_top R with h | h
  · exfalso
    refine hF (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    have : F v ∈ R.toSubmodule := ⟨v, rfl⟩
    rw [h] at this
    exact this
  · intro w
    have : w ∈ R.toSubmodule := by rw [h]; trivial
    obtain ⟨v, hv⟩ := this
    exact ⟨v, hv⟩
end GlobalTheory.ThK.MidJacCell
