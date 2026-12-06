-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.PerConj.ipVal_cev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:49.56648+00:00
-- url     : https://prove2.me/submissions/ac4350ff-ab4a-4cf0-917f-4f06abcdb4a1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_4a.hex_eb.Thm_GlobalTheory_Mem_Col2_PerConj_polOf_cev
import Theorems.hex_92.hex_78.Thm_GlobalTheory_Mem_Col2_PerConj_nfAll_conj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_79.Thm_Formalism_L2_Col_ipFr_apply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ) {n : ℕ} (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.PerConj
theorem _root_.solution (P : Pol ℂ ι n) (w : Fr emb σ n → ℂ) :
    ipVal emb σ lam (cev emb σ lam P) w = pairB lam (polOf (Gr emb σ n) (shiftOf lam) (fr0 emb σ n) w) P := by
  rw [ipVal, ipFr_apply, polOf_cev, nfAll_conj]
end GlobalTheory.Mem.Col2.PerConj
