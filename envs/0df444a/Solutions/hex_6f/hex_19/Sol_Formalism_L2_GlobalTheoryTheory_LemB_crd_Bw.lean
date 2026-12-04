-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.crd_Bw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:18.765381+00:00
-- url     : https://prove2.me/submissions/da24bf80-bb83-42fb-a778-49d7d26bcd71

import Definitions.hex_7d.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IsCrdExists
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
import Theorems.hex_36.hex_66.Thm_Formalism_L2_Col_fnOf_mul
import Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero
import Theorems.hex_48.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_N_mul
import Theorems.hex_97.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_fnOf_mul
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
theorem _root_.solution (T : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (hs : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) (B B' : (D.mem u).C.cls 0 → GL (Fin (D.R.N 0)) D.host.E)
    (hB : ∀ c, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) (B c))
    (hB' : ∀ c, IsLocBasis (D.mem u).A.T (Lk T.atT 0 (Nat.zero_le _) v c : Set _) (B' c))
    (x : ((D.fm u).lat 0).V) (hx : x ∈ (D.fm u).Bw 0 w v) (c : (D.mem u).C.cls 0) :
    crd T B x c ∈ ((intSubm D w ((D.fm u).lam 0)).map
            ((Formalism.L2.Forms.subP (bwA_N D ((D.fm u).tauOf w v) (B c) (B' c))).toLinearMap.restrictScalars (bwA_Ow D w))).map
          (scO (bwA_Ow D w) _ ((bwA_N D ((D.fm u).tauOf w v) (B c) (B' c) ((D.fm u).tauOf w v)).det ^
            ((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift)) := by
  obtain ⟨P, hP, hPe⟩ := (T.bw0 w hw hs v x).1 hx c (B c) (B' c) (hB c) (hB' c)
  have hc : IsCrd T (B c) x c (MvPolynomial.C (∏ τ, (bwA_N D ((D.fm u).tauOf w v) (B c) (B' c) τ).det ^
      shiftOf (lamT u 0) τ) * Formalism.L2.Forms.subP (bwA_N D ((D.fm u).tauOf w v) (B c) (B' c)) P) := by
    intro z
    rw [hPe z, ← bwA_N_mul, fnOf_mul]
  rw [crd_eq T B hc]
  have ho : ∀ τ, τ ≠ (D.fm u).tauOf w v → bwA_N D ((D.fm u).tauOf w v) (B c) (B' c) τ = 1 := by
    intro τ h
    unfold bwA_N
    rw [if_neg h]
  have hprod : ∏ τ, (bwA_N D ((D.fm u).tauOf w v) (B c) (B' c) τ).det ^ shiftOf (lamT u 0) τ =
      (bwA_N D ((D.fm u).tauOf w v) (B c) (B' c) ((D.fm u).tauOf w v)).det ^
        ((D.fm u).lam 0 ((D.fm u).tauOf w v)).detShift := by
    rw [Fintype.prod_eq_single ((D.fm u).tauOf w v) (fun τ h => by rw [ho τ h, Matrix.det_one, one_zpow]), lamT_zero]
    rfl
  rw [hprod, MvPolynomial.C_mul']
  exact ⟨_, ⟨P, Submodule.subset_span hP, rfl⟩, rfl⟩
end Formalism.L2.GlobalTheoryTheory.LemB
