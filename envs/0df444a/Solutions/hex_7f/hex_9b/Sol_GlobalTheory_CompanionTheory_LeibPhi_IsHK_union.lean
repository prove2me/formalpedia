-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.IsHK.union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:47:00.634376+00:00
-- url     : https://prove2.me/submissions/66719f0b-72b2-4ec2-8c98-68296515b1fb

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq
import Definitions.hex_36.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlLastRowEq
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_CompanionTheory_LeibPhi_IsHK_compl
import Theorems.hex_07.hex_70.Thm_GlobalTheory_CompanionTheory_LeibPhi_IsHK_inter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.LeibPhi
namespace IsHK
theorem _root_.solution {H : Subgroup G} {E E' : Set G} (hE : IsHK H E) (hE' : IsHK H E') : IsHK H (E ∪ E') := by
  have := (hE.compl.inter hE'.compl).compl
  rwa [Set.compl_inter, compl_compl, compl_compl] at this
end IsHK
end GlobalTheory.CompanionTheory.LeibPhi
