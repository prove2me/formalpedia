-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.pow_smul_lattice_le_weight_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:41:42.553753+00:00
-- url     : https://prove2.me/submissions/23322a3e-08f6-42dc-b962-29bc77cb46b8

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_pow_smul_mem_weight_lattice
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_pow_smul_mem_weight_lattice
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tt : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (i : ℕ) (hi : i ≤ D.R.m) (h0 : i = 0) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + shiftOf (lamT u i) ((D.fm u).tauOf w v)) :
    ∀ x ∈ (D.fm u).S i w, ((D.mem u).A.T : D.what₂.LL) ^ n • x ∈ (D.fm u).Bw i w v := by
  intro x hx
  change x ∈ Submodule.span _ _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact pow_smul_mem_weight_lattice D u Tt w hw hs v i hi h0 n hn y hy
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [Subring.smul_def, smul_smul, mul_comm, ← smul_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ a hy
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
