-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.ApxAlg.pn_metsOf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:24:51.228384+00:00
-- url     : https://prove2.me/submissions/aaeeb1b7-db85-4e18-956d-324b486ac33b

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_1b.hex_95.Thm_GlobalTheory_CovHt_Link_ApxAlg_gen_pow
import Theorems.hex_ea.hex_3c.Thm_P2M_GlobalTheory_CovHt_Link_ApxAlg_divOf_nsmul__56813259bb22
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_a2.hex_d6.Thm_GlobalTheory_ProjVar_Var_pn_mAdd
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_SeriesValue_ValAt_succ
import Theorems.hex_10.hex_76.Thm_GlobalTheory_ShFam_pn_metsOf_add
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
open AlgebraicGeometry
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.Link.ApxAlg
theorem _root_.solution (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (e : Letter S.Dw → ℤ)
    (y : Pts (Φ.C k).Y σ) (g : (Φ.C k).Y.Fn) (hg : (divOf (Φ.C k) e).GeneratesAt (under y) g) (t : ℕ) (ht : 1 ≤ t) :
    (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ (t • e)) ((cxSt D.what₂.LL).cx _ σ (g ^ t)) y =
      (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ e) ((cxSt D.what₂.LL).cx _ σ g) y ^ t := by
  induction t, ht using Nat.le_induction with
  | base => rw [pow_one, pow_one, one_nsmul]
  | succ t ht ih =>
    have h1 : (divOf (Φ.C k) (t • e)).RegularAt (under y) (g ^ t) := by
      rw [divOf_nsmul']; exact (gen_pow hg t).regularAt
    rw [succ_nsmul, pn_metsOf_add, pow_succ, pow_succ,
      (cxSt D.what₂.LL).pn_mAdd _ _ _ _ _ _ _ _ _ h1 hg.regularAt, ih]
end GlobalTheory.CovHt.Link.ApxAlg
