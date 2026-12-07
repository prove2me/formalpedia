-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.kc_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:33.720937+00:00
-- url     : https://prove2.me/submissions/84686929-08fb-4298-9f0d-db44a3b78bbb

import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_08.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsOpenKc
import Theorems.hex_2f.hex_e2.Thm_UpperTheory_V_Z_Sym_Sig_isOpen_Kc
import Theorems.hex_84.hex_ef.Thm_UpperTheory_V_Z_Sym_Sig_kc_sep
import Theorems.hex_32.hex_bb.Thm_UpperTheory_V_Hi_GlAx_Kc_anti
import Theorems.hex_d8.hex_74.Thm_UpperTheory_V_Hi_GlAx_Kc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution {S : Set (GL (Fin n) k)} (hS : S ∈ nhds (1 : GL (Fin n) k)) : ∃ m, (Kc k n m : Set (GL (Fin n) k)) ⊆ S := by
  by_contra hc
  push_neg at hc
  have hcl : ∀ m, IsClosed ((Kc k n m : Set (GL (Fin n) k)) \ interior S) := fun m =>
    ((Kc k n m).isClosed_of_isOpen (isOpen_Kc m)).sdiff isOpen_interior
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => (Kc k n m : Set (GL (Fin n) k)) \ interior S)
    (fun m _ h => ⟨GlAx.Kc_anti (Nat.le_succ m) h.1, h.2⟩)
    (fun m => by obtain ⟨x, h1, h2⟩ := Set.not_subset.1 (hc m); exact ⟨x, h1, fun h => h2 (interior_subset h)⟩)
    (GlobalTheory.SplitFlip.isCompact_KO.of_isClosed_subset (hcl 0) fun _ h => GlAx.Kc_le 0 h.1) hcl
  have h1 : a = 1 := kc_sep fun m => (Set.mem_iInter.1 ha m).1
  exact (Set.mem_iInter.1 ha 0).2 (h1 ▸ mem_interior_iff_mem_nhds.2 hS)
end UpperTheory.V.Z.Sym.Sig
