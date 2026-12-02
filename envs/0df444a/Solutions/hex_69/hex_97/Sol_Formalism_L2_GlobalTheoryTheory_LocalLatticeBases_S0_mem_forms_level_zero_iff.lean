-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.mem_forms_level_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:58:15.191168+00:00
-- url     : https://prove2.me/submissions/a3f0add0-e8fe-4310-bf09-54a08d443b69

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Theorems.hex_c1.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_rational_stabiliser_trivial
import Theorems.hex_e5.hex_12.Thm_Formalism_L2_Forms_Mu0_iff
import Theorems.hex_19.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_embedding_conj_compat
import Theorems.hex_96.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_function_ext
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u)
    (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :
    φ ∈ (D.mem u).A.Mu0 ↔ ∀ c, φ c ∈ levelZeroValues Tf := by
  rw [Formalism.L2.Forms.Mu0_iff (Tf.val 0 (Nat.zero_le _) rfl)]
  constructor
  · rintro ⟨g, hg, hgφ⟩ c
    have hv := (Submodule.mem_pi.1 (Submodule.mem_inf.1 hg).2) ((Tf.cls 0 (Nat.zero_le _) rfl).y c)
      (Set.mem_univ _)
    have hc : g ((Tf.cls 0 (Nat.zero_le _) rfl).y c) =
        fun z => φ c ((Tf.val 0 (Nat.zero_le _) rfl).eY.symm z) := congrFun hgφ c
    have h2 : (fun z => φ c ((Tf.val 0 (Nat.zero_le _) rfl).eY.symm z)) ∈
        ValC (gramC (gramN D 0 (Nat.zero_le _)) (embT D)) ((D.fm u).lam 0) := hc ▸ hv
    exact h2
  · intro h
    exact Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.adelic_function_ext (Tf.cls 0 (Nat.zero_le _) rfl).lev (embT D)
      (fun τ x => Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.embedding_conj_compat D τ x) ((D.fm u).lam 0)
      (Tf.cls 0 (Nat.zero_le _) rfl).y (Tf.cls 0 (Nat.zero_le _) rfl).y_bij
      (fun c γ hγ hm => rational_stabiliser_trivial Tf hS c γ hγ hm) _ (fun c => h c)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
