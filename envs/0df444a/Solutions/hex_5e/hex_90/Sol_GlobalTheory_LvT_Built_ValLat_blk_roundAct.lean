-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.blk_roundAct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:16.875073+00:00
-- url     : https://prove2.me/submissions/ea55e67a-8671-43cf-a369-21f5f84a68fd

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_d9.hex_20.Thm_Formalism_L2_DIV_actTen
import Theorems.hex_6b.hex_87.Thm_Formalism_MainNotions_product_first_zeroth_parts_comap_sum
import Theorems.hex_d7.hex_37.Thm_Formalism_MainNotions_product_first_zeroth_parts_ten_monomial
import Theorems.hex_44.hex_84.Thm_GlobalTheory_LvT_Built_ValLat_roundAct_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) :
    blk (fun τ => roundAct ℂ n (lam τ) (g τ)) = actP lam (invTrK g) := by
  apply (MvPolynomial.basisMonomials (ι × Fin n × Fin n) ℂ).ext
  intro m
  unfold blk
  rw [Module.Basis.constr_basis]
  have h := Formalism.MainNotions.product_first_zeroth_parts.ten_monomial (fun τ => m.comapDomain (Prod.mk τ) (Prod.mk_right_injective τ).injOn)
  have e : (∑ σ, (m.comapDomain (Prod.mk σ) (Prod.mk_right_injective σ).injOn).mapDomain (Prod.mk σ)) = m := by
    ext ⟨τ, x⟩
    have := congrArg (fun f => f x) (Formalism.MainNotions.product_first_zeroth_parts.comap_sum
      (fun τ => m.comapDomain (Prod.mk τ) (Prod.mk_right_injective τ).injOn) τ)
    exact this
  rw [e] at h
  rw [MvPolynomial.coe_basisMonomials]
  simp only []
  rw [← h]
  refine Eq.trans ?_ (actTen ℂ ι n lam (invTrK g) _).symm
  simp only [roundAct_eq]
  rfl
