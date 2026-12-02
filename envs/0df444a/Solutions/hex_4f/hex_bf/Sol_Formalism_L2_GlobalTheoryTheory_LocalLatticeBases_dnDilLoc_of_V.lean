-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.dnDilLoc_of_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:12:29.670464+00:00
-- url     : https://prove2.me/submissions/e981fb1a-3f33-455c-8f9c-c2454dd83862

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Theorems.hex_59.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ddl_core
import Theorems.hex_f9.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ddl_comp_eq
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_58.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_stabT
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (h : DnDilLocV Tf) : DnDilLoc Tf := by
  intro i hi v c g a k hk hg δ hδ γ η κ hsup hrel hl hfun γ' η' κ' hsup' hrel' hl' hfun'
  obtain ⟨hP, hQ, hW, hf⟩ := h i hi v c g a k hk hg γ η κ hsup hrel hl hfun γ' η' κ' hsup' hrel' hl' hfun'
  have heq := ddl_comp_eq ((Tf.cls i hi).y c).1 ((Tf.cls i hi).y ((D.fm u).dn i v c g)).1
    ((Tf.cls i hi).y ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g))).1 η.1 κ.1 η'.1 κ'.1
    (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1)
    (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1) hrel hrel'
  rw [← map_inv, ← map_mul] at heq
  have e : bc (prV (E := D.host.E) (Tf.atT.eV v).1) (κ.1⁻¹ * η.1⁻¹ * η'.1 * κ'.1) =
      ddlW Tf i hi v ((D.fm u).dn i v c g) ((D.fm u).dn i v c ((a : (D.mem u).A.Fv v) • g)) (γ.1⁻¹ * γ'.1) := by
    unfold ddlW; rw [heq]
  refine ddl_core (Tf.cls i hi).lev (Tf.atT.eV v).1 (Tf.atT.eV v).2 hδ η η' hsup hsup' κ κ' _ e ?_ hW hf
  unfold ddlW
  exact rlv_stabT Tf i hi v _ _ (γ.1⁻¹ * γ'.1) hP hQ
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
