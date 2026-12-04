-- Prove2me | solution 1 for PI.AprimeInfW.embHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:52:46.730475+00:00
-- url     : https://prove2.me/submissions/eb6d6132-e8b2-4519-957f-0a379f0d1409

import Mathlib
import Definitions.hex_57.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEmb
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_8d.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GaugeVolU
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Theorems.hex_dd.hex_5a.Thm_PI_AprimeInfW_blkM_inj
import Theorems.hex_ff.hex_aa.Thm_PI_AprimeInfW_embHom_val
import Theorems.hex_21.hex_9b.Thm_PI_AprimeInfW_std_eq_blkM
import Theorems.hex_7e.hex_b2.Thm_PI_AprimeInfG_restrict_embed
import Theorems.hex_1c.hex_ad.Thm_PI_AprimeInfW_jm_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
namespace PI.AprimeInfW
theorem _root_.solution (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) :
    Function.Surjective (embHom ε hε e) := by
  intro u
  set U := (((u : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) with hU
  set V := ((((u⁻¹ : UstdSub ε S) : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) with hV
  have hUb := std_eq_blkM ε e u
  have hVb := std_eq_blkM ε e u⁻¹
  have hUV : U * V = 1 := Units.mul_inv _
  have hVU : V * U = 1 := Units.inv_mul _
  have h1 : resB e U * resB e V = 1 := by
    apply blkM_inj e
    rw [← blkM_mul, ← hUb, ← hVb, hUV, blkM_one]
  have h2 : resB e V * resB e U = 1 := by
    apply blkM_inj e
    rw [← blkM_mul, ← hUb, ← hVb, hVU, blkM_one]
  have hJ : Uᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε := (u : Formalism.REAL.UJ ε).2
  have hGG : (resB e U)ᴴ * resB e U = 1 := by
    have h3 := blkM_conjTranspose_mul_jm_mul_blkM ε hε e (resB e U)
    rw [← hUb, hJ] at h3
    have h4 : Formalism.REAL.Jm ε = emb0 e 1 + Formalism.REAL.Jm ε * (1 - emb0 e 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, jm_mul_embed ε hε]; abel
    have h5 := add_right_cancel (h4.symm.trans h3)
    have := congrArg (resB e) h5
    rw [restrict_embed, restrict_embed] at this
    exact this.symm
  refine ⟨⟨⟨resB e U, resB e V, h1, h2⟩, ?_⟩, ?_⟩
  · change (resB e U)ᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) * resB e U = Formalism.REAL.Jm (fun _ : Fin k => true)
    rw [jm_true, Matrix.mul_one, hGG]
  · apply Subtype.ext; apply Subtype.ext; apply Units.ext
    rw [embHom_val]
    exact hUb.symm
end PI.AprimeInfW
