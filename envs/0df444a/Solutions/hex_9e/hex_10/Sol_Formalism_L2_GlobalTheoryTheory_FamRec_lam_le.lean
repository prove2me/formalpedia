-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.lam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:35:55.614468+00:00
-- url     : https://prove2.me/submissions/305c3a40-6936-44e9-9c90-0a75ee0807eb

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_81.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_eq
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hLen : ∀ u w, (famOf L m A).lenR u (plF D w) = (L.lenMN u w : ℝ))
    (hcard : ∀ u, Fintype.card ((D.fm u).lat 0).ι = D.duS u) (u : D.what₂.Word) (hd : 0 < D.duS u) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ w, D.what₂.places.resChar w = (D.mem u).A.T → (L.lenMN u w : ℝ) ≤ (D.duS u : ℝ) * c) :
    (famOf L m A).lam u ≤ c := by
  show lamOf L m A u ≤ c
  unfold lamOf
  refine Finset.fold_max_le _ |>.2 ⟨hc, fun z hz => ?_⟩
  have hzT0 : LChain2.prBelow z = (D.mem u).A.T := (Finset.mem_filter.1 hz).2
  have hzT : D.what₂.places.resChar (plB D z) = (D.mem u).A.T := (prBelow_eq D z).symm.trans hzT0
  have h1 := h (plB D z) hzT
  have h2 := hLen u (plB D z)
  have h3 : (fam0 L m A).lenR u z = (L.lenMN u (plB D z) : ℝ) :=
    (congrArg (fun y => (famOf L m A).lenR u y) (plF_plB D z)).symm.trans h2
  have hdM : (fam0 L m A).dM u = (D.duS u : ℝ) := by
    show (Fintype.card ((D.fm u).lat 0).ι : ℝ) = _
    rw [hcard u]
  have hpos : (0 : ℝ) < (D.duS u : ℝ) := by exact_mod_cast hd
  rw [hdM, div_le_iff₀ hpos, h3, mul_comm]
  exact h1
end Formalism.L2.GlobalTheoryTheory.FamRec
