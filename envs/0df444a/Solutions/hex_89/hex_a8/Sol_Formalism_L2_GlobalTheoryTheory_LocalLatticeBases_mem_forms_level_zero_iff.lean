-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_forms_level_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:49:45.335405+00:00
-- url     : https://prove2.me/submissions/12342d06-5321-44b6-a07a-5c005ee720c7

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Theorems.hex_2e.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rational_stabiliser_trivial
import Theorems.hex_e5.hex_12.Thm_Formalism_L2_Forms_Mu0_iff
import Theorems.hex_96.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_function_ext
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u)
    (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :
    φ ∈ (D.mem u).A.Mu0 ↔ ∀ c, φ c ∈ levelZeroValues Tf := by
  rw [Mu0_iff (Tf.val 0 (Nat.zero_le _)) φ]
  constructor
  · intro h c
    obtain ⟨g, hg, hgφ⟩ := Submodule.mem_map.1 h
    have hv := Submodule.mem_pi.1 (Submodule.mem_inf.1 hg).2 ((Tf.cls 0 (Nat.zero_le _)).y c) (Set.mem_univ _)
    have e : g ((Tf.cls 0 (Nat.zero_le _)).y c) = fun z => φ c ((Tf.val 0 (Nat.zero_le _)).eY.symm z) :=
      congrFun hgφ c
    show (fun z => φ c ((Tf.val 0 (Nat.zero_le _)).eY.symm z)) ∈
      ValC (gramC (gramN D 0 (Nat.zero_le _)) (embT D)) ((D.fm u).lam 0)
    rw [← e]
    exact hv
  · intro h
    exact adelic_function_ext (Tf.cls 0 (Nat.zero_le _)).lev (embT D) (embedding_conj_compat D) ((D.fm u).lam 0)
      (Tf.cls 0 (Nat.zero_le _)).y (Tf.cls 0 (Nat.zero_le _)).y_bij (rational_stabiliser_trivial Tf hS) _ (fun c => h c)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
