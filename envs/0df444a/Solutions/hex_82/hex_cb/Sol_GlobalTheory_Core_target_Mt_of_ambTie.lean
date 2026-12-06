-- Prove2me | solution 1 for GlobalTheory.Core.target_Mt_of_ambTie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:46.672221+00:00
-- url     : https://prove2.me/submissions/4c3dbd4d-7f49-4a1d-ad04-753ac85217be

import Mathlib
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_c2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsConjAtOfEmbedding
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorantStatement
import Definitions.hex_0e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegralStatement
import Definitions.hex_1b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetMtOfAmbTie
import Theorems.hex_2d.hex_3b.Thm_GlobalTheory_Core_AmbTieStep_hAt_single
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_Core_AmbTieStep_posAt_of_posDef
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_T_cm_level_hermitian_integral
import Theorems.hex_96.hex_8d.Thm_GlobalTheory_T_muMaxDual_nonpos_of_dual_le
import Theorems.hex_9d.hex_e4.Thm_GlobalTheory_isConjAt_exists_main
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_L2_DIV_isCMSub_cmMax__3b92c5b81347
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Rows Formalism.L2.Indef
open scoped Matrix ComplexOrder
theorem solution : ∀ (D : D7) (Gp : Type) [Group Gp] [Fintype Gp] (Pl0 Tu : Type) (m : ℕ) (A : FamIn D.what₂.LL Gp Pl0 Tu m) (Am : AmbForm D (RowSide.sharp D)) (P : Subgroup Gp) (ψ : P →* D.what₂.LLˣ) (tup : Tu → D.what₂.Tup) (jA : ∀ t, (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] (RowSide.sharp D).Amb (tup t)) (J : AmbIds D A (RowSide.sharp D) Am P ψ tup), AmbTie D A (RowSide.sharp D) Am P ψ tup jA J → ∀ t : Tu, tup t = D.what₂.mu0 → (A.fam.R t).S.Good 1 → (∀ i j, (A.fam.R t).S.H i j ∈ Formalism.DivisionValues.cmMax D.what₂.LL) → (∀ v : InfinitePlace D.what₂.LL, ((A.fam.R t).S.H.map v.embedding).PosDef) → (A.fam.R t).S.ActGood (A.fam.R t).r → (A.fam.R t).S.ActRat (A.fam.R t).r → GlobalTheory.Core.Target (GlobalTheory.Core.Rk.Mt D Am) := by
  intro D Gp _ _ Pl0 Tu m A Am P ψ tup jA J hT t ht hG hcm hpos hAG hAR
  obtain ⟨v0, hv0⟩ := GlobalTheory.isConjAt_exists_main D.what₂.LL ⟨D.what₂.embLL, D.starLL_cx⟩
  have hL := GlobalTheory.T.cm_level_hermitian_integral D.what₂.LL v0 hv0 (A.fam.R t).S hG hcm hpos Gp (A.fam.R t).r hAG hAR
    (A.fam.lvl P ψ).P (A.fam.lvl P ψ).ψ
  have hU : DV.Used D (tup t) := Or.inl ht
  have key : GlobalTheory.Core.Target (Am.MtH (tup t)) := by
    intro hr
    refine GlobalTheory.T.muMaxDual_nonpos_of_dual_le D.what₂.LL (Formalism.DivisionValues.cmMax D.what₂.LL) (isCMSub_cmMax' D.what₂.LL) v0 hv0 (Am.MtH (tup t)) _
      (rH D A P ψ t) (J.eA t hU) (rNab D A P ψ t) (Am.MtH_good _ hU) hr hL.1 ?_ (hT.lat t hU) hL.2.2
    intro v i j
    rw [hT.metric t hU v (GlobalTheory.Core.AmbTieStep.posAt_of_posDef _ v (hL.2.1 v)), GlobalTheory.Core.AmbTieStep.hAt_single]
  show GlobalTheory.Core.Target (Am.MtH D.what₂.mu0)
  rw [← ht]
  exact key
