-- Prove2me | solution 1 for GlobalTheory.AdTh.GenConst.idx_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:59.534481+00:00
-- url     : https://prove2.me/submissions/55ecdc8a-5c4b-4af6-a347-739bf79d7e4e

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadingEqThP
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticFibreDescriptionUniqueStatement
import Definitions.hex_d5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOneThetaNeZeroOnIdealHalfLatticeStatement
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowGeneratorEqConstMulVacuumTheta
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.GenConst
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped ComplexConjugate Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
theorem solution {X : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx idx' : Fin g ≃ X.Ψ × Fin r}
    (hs : IsSympl X bas) (h : ∀ x v j, pv X idx x v j = pv X idx' x v j) : idx = idx' := by
  obtain ⟨x, hx⟩ := (GlobalTheory.frames_isConnected E r X).nonempty
  have hsp := ((hx_laws E r X g bas idx 0 hs Even.zero x hx).2.2.2.2.2.2.1 _ X.Λ_span).1
  refine Equiv.ext fun j => ?_
  have key : ∀ z : Fin g → ℂ, z j = z (idx.symm (idx' j)) := fun z => by
    have hz : z ∈ Submodule.span ℝ (pv X idx x '' (X.Λ : Set (Fin r → E))) := hsp ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, -, rfl⟩ := hz
      rw [h]
      simp [pv]
    | zero => rfl
    | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ← ha, ← hb]
    | smul t a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ← ha]
  by_contra hne
  have := key (Pi.single j 1)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h => hne (idx.symm_apply_eq.1 h).symm] at this
  exact one_ne_zero this
