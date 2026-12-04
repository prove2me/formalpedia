-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.quot_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:11:01.81016+00:00
-- url     : https://prove2.me/submissions/16553729-102a-48c1-847e-1eaaea0fc009

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_40.hex_7c.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_maj
import Theorems.hex_3b.hex_d2.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV_bot
import Theorems.hex_c0.hex_ac.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_invC
import Theorems.hex_1f.hex_84.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_metQ
import Theorems.hex_cb.hex_3f.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_invK
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_53.hex_65.Thm_Formalism_L2_DIV_BlockDat_Pq_surj
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_ce.hex_80.Thm_Formalism_L2_DIV_BlockDat_vE_rat
import Theorems.hex_63.hex_52.Thm_Formalism_L2_DIV_CSD_actMat_unitary
import Theorems.hex_d0.hex_8d.Thm_Formalism_L2_DIV_map_surj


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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (hu : QuotUnitary) (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (Z : Submodule K B.S.Forms) (hZ : ∀ g, Z ≤ Z.comap (B.r g)) (g : G)
    (ρ : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) K)
    (hρ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (ρ *ᵥ x) = B.r g (B.toF ⟨X, ⊥, 1⟩ Z x)) (v : InfinitePlace K) (x y : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v (ρ *ᵥ x) (ρ *ᵥ y) = Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ⟨X, ⊥, 1⟩ Z) v x y := by
  obtain ⟨RK, RK', hvR, hRR, hN⟩ := blk_invK B hv0 h X hX Z hZ g ρ hρ
  have key := blk_invC hu v.embedding B.S.H (B.vE ⟨X, ⊥, 1⟩) (B.S.actMat B.r g) (B.HV ⟨X, ⊥, 1⟩) (B.Pq ⟨X, ⊥, 1⟩ Z)
    RK RK' ρ (blk_HV_bot B X) (BlockDat.vE_rat (B := B) (ℓ := ⟨X, ⊥, 1⟩) hv0 h hX) (h.actRat g)
    (BlockDat.HV_pos (B := B) (ℓ := ⟨X, ⊥, 1⟩) hv0 h hX v)
    (map_surj _ _ (BlockDat.Pq_surj (B := B) (ℓ := ⟨X, ⊥, 1⟩) (Z := Z) hv0 h hX)) hvR hRR
    (B.S.actMat_unitary B.r h.act g) hN
  have hm := blk_metQ _ _ _ (BlockDat.XQ_quot (B := B) (ℓ := ⟨X, ⊥, 1⟩) (Z := Z) hv0 h hX) v
  have e := blk_maj (B.XQ ⟨X, ⊥, 1⟩ Z) (B.XQ ⟨X, ⊥, 1⟩ Z) v ρ 1 (by rw [one_smul, hm, key]) x y
  rw [e, one_mul]
end Formalism.IndefR.CxPass.BlockMetrics
