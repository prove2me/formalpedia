-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:48:24.913353+00:00
-- url     : https://prove2.me/submissions/fc91243c-e55d-46fa-9ff6-c0a312c7206d

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_ba.hex_67.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_nonneg
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_3d.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_iso
import Theorems.hex_aa.hex_0e.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_decomp
import Theorems.hex_81.hex_9e.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_nrm_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (_hc : StarConj E) (hΛ : Submodule.IsLattice E Λ) (hz : F.zt = F.fl.z)
    (hz' : F'.zt = F'.fl.z) (hz'' : F''.zt = F''.fl.z) (hG'' : Gval F F'' ≠ 0)
    (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) {x : S.V} (hx : x ∈ radL Λ F F' F'' β) :
    ∃ th ∈ Hp Λ F F'', ∃ y ∈ Ylift Λ F F'', ∃ y'' ∈ Ylift' Λ F F'', x = th + y ∧ β x = th + y'' ∧
      ∀ τ : E →+* ℂ, nrm S τ y = nrm S τ y'' ∧ nrm S τ y ≤ nrm S τ x := by
  have hU' := a_HU Λ hΛ F F' hz hz'
  have hU'' := a_HU Λ hΛ F F'' hz hz''
  obtain ⟨th, hth, y, hy, y'', hy'', e1, e2⟩ := k_decomp hP hU' hU'' hG'' hx
  refine ⟨th, hth, y, hy, y'', hy'', e1, e2, fun τ => ?_⟩
  have o1 : S.hT th y = 0 := c_symm0 (c_mem_orth.1 hth y hy.1)
  have o2 : S.hT th y'' = 0 := c_symm0 (c_mem_orth.1 hth y'' hy''.1)
  have n1 : nrm S τ x = nrm S τ th + nrm S τ y := by rw [e1]; exact k_nrm_add τ o1
  have n2 : nrm S τ (β x) = nrm S τ th + nrm S τ y'' := by rw [e2]; exact k_nrm_add τ o2
  have n3 : nrm S τ (β x) = nrm S τ x := by unfold nrm; rw [c_iso hP]
  have n4 : 0 ≤ nrm S τ th := p_nonneg hPos τ (c_Hp_orthXplus Λ hU'' hth)
  constructor <;> linarith
end Formalism.MainNotions.LatticeGluingRadicals
