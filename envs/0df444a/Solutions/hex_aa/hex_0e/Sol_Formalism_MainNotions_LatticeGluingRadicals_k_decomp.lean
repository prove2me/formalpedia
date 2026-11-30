-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:40.361539+00:00
-- url     : https://prove2.me/submissions/6ea708d9-2d66-48b0-a609-6d9c2715a857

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
import Theorems.hex_ca.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_double_span_is_compl_orth
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_b0.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus__c4288ce1ecc7
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_beta_orthXplus
import Theorems.hex_e2.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radL
import Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_rad_sub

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
variable {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) (hU' : HU Λ F F') (hU'' : HU Λ F F'')
    (hG'' : Gval F F'' ≠ 0) {x : S.V} (hx : x ∈ radL Λ F F' F'' β) :
    ∃ th ∈ Hp Λ F F'', ∃ y ∈ Ylift Λ F F'', ∃ y'' ∈ Ylift' Λ F F'', x = th + y ∧ β x = th + y'' := by
  have hc := double_span_is_compl_orth F F'' hG''
  have htop : x ∈ U2 F F'' ⊔ orth S (U2 F F'') := by rw [hc.sup_eq_top]; trivial
  obtain ⟨y, hy, th, hth, e⟩ := Submodule.mem_sup.1 htop
  have hyU : y ∈ UUE Λ F F'' := by rw [hU'']; exact hy
  have hthH : th ∈ Hp Λ F F'' := by unfold Hp; rw [hU'']; exact hth
  have hxH : x ∈ Hp Λ F F' := (c_mem_radL.1 hx).1
  have hy1 : y ∈ orth S (Xplus F) := by
    have : y = x - th := by rw [← e]; abel
    rw [this]
    exact sub_mem (c_Hp_orthXplus Λ hU' hxH) (c_Hp_orthXplus Λ hU'' hthH)
  refine ⟨th, hthH, y, ⟨hyU, hy1⟩, β x - th, ⟨?_, ?_⟩, by rw [← e]; abel, by abel⟩
  · have : β x - th = y - (x - β x) := by rw [← e]; abel
    rw [this]
    exact sub_mem hyU (k_rad_sub hU'' hG'' hx)
  · exact sub_mem (c_beta_orthXplus hP (c_Hp_orthXplus' Λ hU' hxH)) (c_Hp_orthXplus' Λ hU'' hthH)
end Formalism.MainNotions.LatticeGluingRadicals
