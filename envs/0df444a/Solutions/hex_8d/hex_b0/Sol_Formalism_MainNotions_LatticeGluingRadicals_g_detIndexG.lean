-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.g_detIndexG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:22:25.043135+00:00
-- url     : https://prove2.me/submissions/89661467-326d-403e-9107-ed907465d21f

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
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_mono
import Theorems.hex_de.hex_61.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_mul
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_c8.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_inf
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_1e.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_genIdx_via
import Theorems.hex_f4.hex_15.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dualIn_anti
import Theorems.hex_d3.hex_8c.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_le
import Theorems.hex_82.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_dual_facts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (hst : g_StarInt E) : g_DetIndexG S := by
  intro M₁ M₂ hle hfg hspan hnd
  have hfg2 : M₂.FG := g_fg_le hfg hle
  obtain ⟨f1, s1, d1⟩ := g_dual_facts hst hnd hfg rfl
  obtain ⟨f2, s2, d2⟩ := g_dual_facts hst hnd hfg2 hspan.symm
  have cM : g_Comm M₁ M₂ := g_Comm_of_span hfg (le_of_eq hspan)
  have hanti : dualIn S M₁ ≤ dualIn S M₂ := g_dualIn_anti hle hspan
  have le1 : g_idx (dualIn S M₂) (dualIn S M₁) ≤ g_idx M₁ M₂ := g_dual_le hst M₁ M₂ hfg cM hle
  have le2 := g_dual_le hst (dualIn S M₂) (dualIn S M₁) f2 (g_Comm_of_span f2 (by rw [s2, s1])) hanti
  rw [d1, d2] at le2
  have heq : g_idx (dualIn S M₂) (dualIn S M₁) = g_idx M₁ M₂ := le_antisymm le1 le2
  have hD1 : M₂ ⊓ dualIn S M₁ ≤ dualIn S M₁ := inf_le_right
  have hD2 : M₂ ⊓ dualIn S M₁ ≤ M₂ := inf_le_left
  have c1 : g_Comm (dualIn S M₂) (M₂ ⊓ dualIn S M₁) :=
    g_Comm_inf (g_Comm_of_span f2 (by rw [s2, hspan])) (g_Comm_of_span f2 (by rw [s2, s1]))
  have c2 : g_Comm M₁ (M₂ ⊓ dualIn S M₁) :=
    g_Comm_inf cM (g_Comm_of_span hfg (by rw [s1]))
  have g2 := g_genIdx_via f2 hfg2 (hD1.trans hanti) hD2 c1 (g_Comm_mono c2 hle le_rfl)
  have g1 := g_genIdx_via f1 hfg hD1 (hD2.trans hle) (g_Comm_mono c1 hanti le_rfl) c2
  have m1 := g_idx_mul hD1 hanti
  have m2 := g_idx_mul hD2 hle
  have hn : 0 < g_idx M₁ M₂ := g_idx_pos hfg cM
  have hb : 0 < g_idx M₂ (M₂ ⊓ dualIn S M₁) := g_idx_pos hfg2 (g_Comm_mono c2 hle le_rfl)
  have hn' : (0 : ℝ) < (g_idx M₁ M₂ : ℝ) := by exact_mod_cast hn
  have hb' : (0 : ℝ) < (g_idx M₂ (M₂ ⊓ dualIn S M₁) : ℝ) := by exact_mod_cast hb
  have key : genIdx S (dualIn S M₂) M₂ = genIdx S (dualIn S M₁) M₁ * (g_idx M₁ M₂ : ℝ) ^ 2 := by
    rw [g2, g1, ← m1, ← m2, heq]
    push_cast
    field_simp
  show Real.sqrt (genIdx S (dualIn S M₂) M₂) = Real.sqrt (genIdx S (dualIn S M₁) M₁) * (g_idx M₁ M₂ : ℝ)
  rw [key, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hn'.le]
end Formalism.MainNotions.LatticeGluingRadicals
