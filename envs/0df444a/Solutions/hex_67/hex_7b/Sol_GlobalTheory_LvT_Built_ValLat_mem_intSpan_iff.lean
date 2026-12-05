-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.mem_intSpan_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:44.537353+00:00
-- url     : https://prove2.me/submissions/7ff5dd15-2bd0-403d-acdd-40113324df67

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
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_21.hex_a4.Thm_GlobalTheory_LvT_Built_ValLat_mem_closure_iff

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
theorem solution (D : D7) (w : D.what₂.places.Pl) {n : ℕ} (lam lam' : D.what₂.Tau → DomWeight n)
    (hl : ∀ τ, (lam τ).natW = (lam' τ).natW) (z : Pol ℂ D.what₂.Tau n) :
    z ∈ IntSpan D w lam ↔ ∃ z₀ ∈ localization₂ (D.plEq w).asIdeal (delStd D.what₂.LL lam'), z = MvPolynomial.map D.what₂.embLL z₀ := by
  have hd : ∀ τ, delSq ℤ n (lam τ) = delSq ℤ n (lam' τ) := fun τ => by unfold delSq; rw [hl τ]
  unfold IntSpan
  simp only [hd]
  exact mem_closure_iff D.what₂.embLL (D.plEq w) (Ow D w) (D.val_nonneg_iff w) lam' z
