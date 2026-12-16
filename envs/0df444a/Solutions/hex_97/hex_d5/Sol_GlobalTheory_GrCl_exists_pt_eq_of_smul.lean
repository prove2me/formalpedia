-- Prove2me | solution 1 for GlobalTheory.GrCl.exists_pt_eq_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:01:06.75004+00:00
-- url     : https://prove2.me/submissions/bfe7339c-6100-4738-91d1-261997f672f4

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependentStatement
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierIndependentSpanIff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
open GlobalTheory.ProjSpace (pt_eq_pt_iff pt_str span_range_eq_top_iff_ne_zero)
namespace GlobalTheory.GrCl
theorem _root_.solution {O K : Type} [CommRing O] [Field K] {N : ℕ} (g : O →+* K) {v v' : Fin (N + 1) → K}
    (hv : Ideal.span (Set.range v) = ⊤) (r : Kˣ) (h : v' = (r : K) • v) : ∃ hv', pt g v hv = pt g v' hv' := by
  have h0 : v' ≠ 0 := h ▸ smul_ne_zero r.ne_zero (span_range_eq_top_iff_ne_zero.1 hv)
  exact ⟨span_range_eq_top_iff_ne_zero.2 h0, (pt_eq_pt_iff g _ _).2 ⟨r, h⟩⟩
end GlobalTheory.GrCl
