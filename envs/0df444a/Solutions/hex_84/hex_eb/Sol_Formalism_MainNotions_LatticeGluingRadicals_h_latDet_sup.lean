-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_latDet_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:12.091289+00:00
-- url     : https://prove2.me/submissions/7f2be8c0-4c43-48c1-a520-4b70ab58a262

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
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_af.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_eq
import Theorems.hex_1e.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_genIdx_via
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_facts
import Theorems.hex_a2.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_starInt
import Theorems.hex_ec.hex_52.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_sup
import Theorems.hex_46.hex_33.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_sup
import Theorems.hex_eb.hex_ef.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_dualIn_sup
import Theorems.hex_44.hex_1e.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_genIdx_self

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {U₁ U₂ : Submodule E S.V} (hd : U₁ ⊓ U₂ = ⊥)
    (ho : ∀ x ∈ U₁, ∀ y ∈ U₂, S.hT x y = 0) (h1 : U₁ ⊓ orth S U₁ = ⊥) (h2 : U₂ ⊓ orth S U₂ = ⊥)
    {M N : Submodule (𝓞 E) S.V} (fM : M.FG) (fN : N.FG) (hM : spanE S M = U₁) (hN : spanE S N = U₂) :
    latDet S (M ⊔ N) = latDet S M * latDet S N := by
  obtain ⟨fM', sM', -⟩ := g_dual_facts g_starInt h1 fM hM
  obtain ⟨fN', sN', -⟩ := g_dual_facts g_starInt h2 fN hN
  obtain ⟨cA, cB, gM⟩ := h_genIdx_self h1 fM hM
  obtain ⟨cA', cB', gN⟩ := h_genIdx_self h2 fN hN
  have hMU : M ≤ toO S U₁ := hM ▸ g_le_span M
  have hNU : N ≤ toO S U₂ := hN ▸ g_le_span N
  have hMU' : dualIn S M ≤ toO S U₁ := sM' ▸ g_le_span _
  have hNU' : dualIn S N ≤ toO S U₂ := sN' ▸ g_le_span _
  have sD : spanE S ((dualIn S M ⊓ M) ⊔ (dualIn S N ⊓ N)) = U₁ ⊔ U₂ := by
    rw [h_span_sup, ← g_span_eq cB inf_le_right, ← g_span_eq cB' inf_le_right, hM, hN]
  have c1 : g_Comm (dualIn S M ⊔ dualIn S N) ((dualIn S M ⊓ M) ⊔ (dualIn S N ⊓ N)) :=
    g_Comm_of_span (fM'.sup fN') (by rw [sD, h_span_sup, sM', sN'])
  have c2 : g_Comm (M ⊔ N) ((dualIn S M ⊓ M) ⊔ (dualIn S N ⊓ N)) :=
    g_Comm_of_span (fM.sup fN) (by rw [sD, h_span_sup, hM, hN])
  have g := g_genIdx_via (fM'.sup fN') (fM.sup fN) (sup_le_sup inf_le_left inf_le_left)
    (sup_le_sup inf_le_right inf_le_right) c1 c2
  rw [h_idx_sup hd hMU' inf_le_left hNU' inf_le_left, h_idx_sup hd hMU inf_le_right hNU inf_le_right] at g
  show Real.sqrt (genIdx S (dualIn S (M ⊔ N)) (M ⊔ N)) =
    Real.sqrt (genIdx S (dualIn S M) M) * Real.sqrt (genIdx S (dualIn S N) N)
  rw [h_dualIn_sup ho hM hN, g, gM, gN, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_div_mul_comm]
end Formalism.MainNotions.LatticeGluingRadicals
