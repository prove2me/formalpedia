-- Prove2me | solution 1 for GlobalTheory.RepsObj.isOpenLev_of_finCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:56.705849+00:00
-- url     : https://prove2.me/submissions/7000e5c9-d834-42a8-aac6-363cc0d9ad1a

import Mathlib
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_Member_PrincLevel_finCong_mem_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsObj
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting hiding levJ
variable {D : D7}
namespace GlobalTheory.RepsObj
theorem _root_.solution (V : HSp D) {J : Subgroup (Bridge.Gf V)} {N : ℕ} (hN : 0 < N)
    (hK : ∀ k : GA D V, GlobalTheory.Member.FinCong V N k → fin V k ∈ J) : IsOpenLev V J := by
  obtain ⟨-, -, -, -, hg, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (GlobalTheory.Member.PrincLevel.finCong_mem_nhds V hN) hK)
end GlobalTheory.RepsObj
