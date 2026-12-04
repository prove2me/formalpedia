-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.transfer_from_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:11.795394+00:00
-- url     : https://prove2.me/submissions/ab6d5c1b-1dfa-4ac2-bd38-9283a91f04fb

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_63.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_mul_self
import Theorems.hex_0e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_comm_typeProj
import Theorems.hex_bf.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_intG
import Theorems.hex_2b.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_tmat_unitary
import Theorems.hex_2e.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_contr_unitary
import Theorems.hex_06.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_move
import Theorems.hex_34.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_adj
import Theorems.hex_a3.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_transfer_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution : TransferFromRep := by
  intro K _ _ _ _ Γ _ _ D0 D1 B H0 H1 χ0 χ1 hF hL hRows hGL hGI hEC hEO hES hEI hEA hDM hXI hNS
  have hI' : ∀ (g : Γ) v (x y : Fin B.Dg → K),
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin B.Dg)) B.Xg v (B.ρ g *ᵥ x) (B.ρ g *ᵥ y) =
        Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin B.Dg)) B.Xg v x y := hGI
  exact transfer_gen (B.amb H0 χ0 H1 χ1) (fun s i => B.ρ (B.γ s i)) (fun s i => B.ρ (B.γ s i)⁻¹) hF hL hRows
    Fintype.card_pos (typeProj_mul_self _ _ _) (typeProj_mul_self _ _ _)
    (fun s => comm_typeProj _ _ _ _ (hEC s)) (fun s => comm_typeProj _ _ _ _ (hEC s))
    (typeProj_intG _ _ _ _ hGL) (typeProj_intG _ _ _ _ hGL)
    (typeProj_adj B.Xg _ _ _ hI') (typeProj_adj B.Xg _ _ _ hI')
    hEO.1 hEO.2 hES hEI hEA
    (fun s i => hGL _) (fun s i => hGL _)
    (fun s i v => contr_unitary (tmat_unitary B.Xg hF v _ (hI' _ v)))
    (fun s i v => contr_unitary (tmat_unitary B.Xg hF v _ (hI' _ v)))
    (fun s i v x y => maj_move B.Xg B.ρ hI' _ v x y)
    (fun s i => hEC s _)
    hDM hXI hNS
end Formalism.L2.GlobalTheoryTheory.DivPassage2
