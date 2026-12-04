-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dnMvL_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:17:50.750785+00:00
-- url     : https://prove2.me/submissions/5654fb23-f1f0-403a-9e29-7572ae01a831

import Definitions.hex_91.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfPt
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)) (hg : g ≠ 0) :
    ∃ p : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) ×
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) × T.cls0.lev.U,
      DnMvL T v c g p.1 p.2.1 p.2.2 := by
  obtain ⟨γ, η, κ, h⟩ := T.down_natural_level_zero v c g hg
  exact ⟨(γ, η, κ), h⟩
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
