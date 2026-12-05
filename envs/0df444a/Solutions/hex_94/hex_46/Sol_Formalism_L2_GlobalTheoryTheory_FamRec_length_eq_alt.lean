-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.length_eq_alt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:31.546923+00:00
-- url     : https://prove2.me/submissions/0963c315-86a8-473a-a649-7a8c139897bb

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_93.hex_c1.Thm_Formalism_BasicNotions_D7_MramL_fg
import Theorems.hex_f3.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_itD_le
import Theorems.hex_02.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_length_twist
import Theorems.hex_34.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ramE_plF
import Theorems.hex_cf.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_rk_eq_of_commens
import Theorems.hex_2f.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_span_MramL
import Theorems.hex_fa.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nonneg
import Theorems.hex_c6.hex_7f.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_index_finsupp
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
theorem ramIdx_pos' (w : D.what₂.places.Pl) : (0 : ℝ) < (D.what₂.places.ramIdx w : ℝ) := by
  exact_mod_cast D.what₂.places.ramIdx_pos w
end Formalism.L2.GlobalTheoryTheory.FamRec
end
end
section
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
section Rec
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem lenEq_of (hLT : LenTwist) : LenEq := by
  intro D L m A hNu hC hτ hNI' u w
  have hNI : ∀ u, L.NuLat u ≤ itD L u := hNI'
  have hτ0 := tauZ_nonneg L hτ
  have hNM : L.NuLat u ≤ DV.MramL D u := le_trans (hNI u) (itD_le L hτ u)
  have hrk := rk_eq_of_commens L hτ hC hNI u
  have hri := slopeLatticeData.relIndex_ne_zero (D.div.Nu u).b (D.div.Nu u).X (D.div_good.2 u) (D.MramL_fg u) hNM hrk
  obtain ⟨k, hk, -⟩ := slopeLatticeData.index_finsupp _ _ hri
  have : FiniteDimensional D.what₂.LL (D.div.Nu u).V := Module.Finite.of_basis (D.div.Nu u).b
  have htw := hLT D.what₂.LL (D.div.Nu u).V (tauZ L) (DV.MramL D u) (L.NuLat u) hτ0 (D.MramL_fg u)
    (span_MramL u) (hNI u) (plF D w)
  have h3 := hNu.2.2 u w (k (plF D w)) (hk (plF D w))
  rw [hk (plF D w)] at htw
  have htw' : ((k (plF D w) : ℕ) : ℕ∞) = slopeLatticeData.lenAt (plF D w) (itD L u) (L.NuLat u) +
      ((finrank D.what₂.LL (D.div.Nu u).V * (tauZ L (plF D w)).toNat : ℕ) : ℕ∞) := htw
  clear htw
  set a := slopeLatticeData.lenAt (plF D w) (itD L u) (L.NuLat u) with ha
  have hatop : a ≠ ⊤ := by
    intro h; rw [h, top_add] at htw'; exact ENat.natCast_ne_top _ htw'
  have hanat : (a.toNat : ℕ∞) = a := ENat.natCast_toNat hatop
  have hsum : k (plF D w) = a.toNat + finrank D.what₂.LL (D.div.Nu u).V * (tauZ L (plF D w)).toNat := by
    have := htw'
    rw [← hanat] at this
    exact_mod_cast this
  have htau : ((tauZ L (plF D w) : ℤ) : ℝ) = ((tauZ L (plF D w)).toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (hτ0 (plF D w))).symm
  have hcard : (Fintype.card (D.div.Nu u).ι : ℝ) = (finrank D.what₂.LL (D.div.Nu u).V : ℝ) := by
    rw [Module.finrank_eq_card_basis (D.div.Nu u).b]
  have he := ramIdx_pos' w
  show (((a.toNat : ℕ) : ℝ) + (Fintype.card (D.div.Nu u).ι : ℝ) * ((tauZ L (plF D w) : ℤ) : ℝ)) /
    LChain2.ramE (plF D w) = _
  rw [hcard, htau, ramE_plF]
  have h4 : ((a.toNat : ℝ) + (finrank D.what₂.LL (D.div.Nu u).V : ℝ) * ((tauZ L (plF D w)).toNat : ℝ)) =
      (k (plF D w) : ℝ) := by rw [hsum]; push_cast; ring
  rw [h4, h3]
  field_simp
end Rec
end Formalism.L2.GlobalTheoryTheory.FamRec
end
end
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
theorem solution : LenEq := by
  exact lenEq_of length_twist
