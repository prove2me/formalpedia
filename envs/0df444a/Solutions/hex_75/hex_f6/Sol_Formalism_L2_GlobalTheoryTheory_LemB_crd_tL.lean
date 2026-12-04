-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.crd_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:34:40.794638+00:00
-- url     : https://prove2.me/submissions/8143e537-c516-4ee3-a938-d35cb2741f3b

import Definitions.hex_7d.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IsCrdExists
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
import Theorems.hex_36.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_LemB_crd_S
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (T : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w)
    (B : (D.mem u).C.cls 0 → GL (Fin (D.R.N 0)) D.host.E)
    (hB : ∀ c, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) (B c)) (b : ℤ)
    (y : ((D.fm u).lat 0).V) (hy : y ∈ tL D u w b ((D.fm u).S 0 w)) (c : (D.mem u).C.cls 0) :
    crd T B y c ∈ (intSubm D w ((D.fm u).lam 0)).map (scO (bwA_Ow D w) _ (((D.mem u).A.T : ℂ) ^ b)) := by
  obtain ⟨x, hx, hxy⟩ := hy
  have hc : IsCrd T (B c) y c ((((D.mem u).A.T : ℂ) ^ b) • crd T B x c) := by
    intro z
    rw [hxy, map_smul]
    show (((D.mem u).A.T : ℂ) ^ b) * (D.fm u).emb 0 x c z = _
    rw [crd_spec T B x c z]
    rfl
  rw [crd_eq T B hc]
  exact ⟨_, crd_S T w hw B hB x hx c, rfl⟩
end Formalism.L2.GlobalTheoryTheory.LemB
