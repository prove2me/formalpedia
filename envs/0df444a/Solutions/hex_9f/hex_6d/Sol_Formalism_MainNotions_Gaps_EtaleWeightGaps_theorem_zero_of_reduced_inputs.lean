-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_of_reduced_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:05:33.053655+00:00
-- url     : https://prove2.me/submissions/b11c828e-2a9d-41ff-b180-6c04eb491047

import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
import Definitions.hex_57.hex_0e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyZeroChoice
import Definitions.hex_98.hex_c1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsGlobalFamilyQuotientBounded
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Theorems.hex_1e.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_InBasis
import Theorems.hex_84.hex_22.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_InCurve
import Theorems.hex_88.hex_b6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_InTie
import Theorems.hex_9a.hex_ef.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_InLiftC
import Theorems.hex_a3.hex_85.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_Heights
import Theorems.hex_11.hex_c9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_CombBound
import Theorems.hex_af.hex_a4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_TiedW
import Theorems.hex_7c.hex_bd.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_TiedTh
import Theorems.hex_88.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_TiedEt
import Theorems.hex_bb.hex_55.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tr_InContainMR
import Theorems.hex_ef.hex_0b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_prime
import Theorems.hex_32.hex_7d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_shortG_of_scalB
import Theorems.hex_91.hex_19.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_inContainM_of
import Theorems.hex_84.hex_b8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_sub_basis
import Theorems.hex_3a.hex_6e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_zChoice
import Theorems.hex_58.hex_a3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_iterated_weight_at_vanishingOrder
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ka_eq_addL
import Theorems.hex_52.hex_13.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoP_eq_finrank
import Theorems.hex_79.hex_2e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rz_eq_finrank
import Theorems.hex_32.hex_5b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_named_inputs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
section Tr
variable (G : GlobalFamilyData X ka wL wF) (rz : ℕ) (alz : Fin rz → Fin (WeightFamilies.dimY D j) → ℕ)
    (th0 : Fin rz → B.Cusp j (X.wF0 wL wF))
    (zc : Fin rz → ((Fin (WeightFamilies.dimY D j + 1) × Fin G.N) →₀ ℕ) →₀ B.Cusp j ka) (rq : ℕ) (th : Fin rq → B.Mlat j ka)
end Tr
private theorem size_nonneg_lemma (w : WeightFamilies.Wt D j) : 0 ≤ w.size := by
  unfold WeightFamilies.Wt.size
  positivity
end Formalism.MainNotions.Gaps.EtaleWeightGaps
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution : Conclusion1OfCombR (D := D) (B := B) (P := P) := by
  unfold Conclusion1OfCombR
  intro large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hC hLat hSup hLAM hQ
    G Gc PH Prw Pet Pd Qf hW hTh hEt hDH hDS hDL hPd hG4 hGq hRd hRho hRhoP hPoly hB hCu hTie hLC
    hIM hCB hHt

  obtain ⟨-, hSet, hScal, -, hH2, -, -, -⟩ := id hC
  obtain ⟨hkn, -, -, -, -, -, -, -, -, -, -, -, -, hnV, hL, hF, -, -, hDT, -, -, -, -, -, -, -⟩ := hSet
  obtain ⟨hLn, -, -⟩ := hL
  obtain ⟨-, -, hH2c, hH2d⟩ := hH2
  have hwt := (iterated_weight_at_vanishingOrder (X j h1 h2) wL wF T hDT).trans (ka_eq_addL hF hLn (hkn.trans hnV)).symm

  obtain ⟨hs0, hsK⟩ := shortG_of_scalB hScal hG4
  unfold ShortG at hs0 hsK
  obtain ⟨Sh0, hSh0sub, hSh0span, hSh0bd⟩ := hs0
  obtain ⟨ShK, hShKsub, hShKspan, hShKbd⟩ := hsK

  obtain ⟨rz, alz, th0, zc, hal, hth0, hzc, hdet, hspan⟩ :=
    exists_zChoice (X j h1 h2) ka wL wF T hwt G.w Sh0

  obtain ⟨e, heSh, heTop⟩ :=
    exists_sub_basis (K := B.KO) ShK hShKspan (WeightFamilies.MggK B K.CRm T (cc D large₂ C2 A2 CR wL) j ka)
  have hMtop : Submodule.span B.KO (B.Mlat j ka : Set (B.Cusp j ka)) = ⊤ := by
    have hL0 : Submodule.IsLattice B.KO (B.Mlat j ka) := hLat
    obtain ⟨-, hsp⟩ := hL0
    exact hsp
  have heM : ∀ i, e i ∈ B.Mlat j ka := fun i => hH2d (hShKsub (Finset.mem_coe.2 (heSh i)))
  let th : Fin (finrank B.KO (B.Cusp j ka ⧸ WeightFamilies.MggK B K.CRm T (cc D large₂ C2 A2 CR wL) j ka)) →
      B.Mlat j ka := fun i => ⟨e i, heM i⟩
  have hGq' : Gc ≤ WeightFamilies.PPv D large₂ Ch Ah := hGq

  have hTZ : (G.setZQ rz alz th0 zc _ th).TiedZ S T Gc := by
    unfold GlobalFamilyData.TiedZ
    exact ⟨fun k => ⟨hSh0sub (Finset.mem_coe.2 (hth0 k)), hH2c (hSh0sub (Finset.mem_coe.2 (hth0 k))),
      hSh0bd _ (hth0 k), hal k⟩, hzc, hdet⟩

  have hTQ : (G.setZQ rz alz th0 zc _ th).TiedQ large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Ch Ah := by
    unfold GlobalFamilyData.TiedQ
    exact ⟨(rhoP_eq_finrank B K.CRm T (cc D large₂ C2 A2 CR wL) j ka hMtop).symm,
      fun i => hShKsub (Finset.mem_coe.2 (heSh i)), heTop,
      fun i => (hShKbd _ (heSh i)).trans (mul_le_mul_of_nonneg_right hGq' (size_nonneg_lemma ka))⟩

  have hIZ : ∀ la, InContainZ (G.setZQ rz alz th0 zc _ th) la S T := by
    intro la
    unfold InContainZ
    refine le_trans (Submodule.span_mono ?_) (hspan la)
    rintro v ⟨al, θ, hsum, -, hv⟩
    exact ⟨al, θ, hsum, by rw [hSh0span]; exact Submodule.mem_top, hv⟩

  obtain ⟨la0⟩ := exists_prime B.KO
  have hR := hRho
  unfold ShareRhoR at hR
  have hRz : ShareRho (D := D) (j := j) T (G.setZQ rz alz th0 zc _ th).rz
      ((X j h1 h2).rk ka (B.Mlat j ka)) := by
    unfold ShareRho
    exact (congrArg (fun n : ℕ => (n : ℝ))
      (rz_eq_finrank (G.setZQ rz alz th0 zc _ th) S T Gc la0 hTZ (hIZ la0)).symm).trans_le (hR la0)
  have hRq : ShareRhoP (D := D) (j := j) T (G.setZQ rz alz th0 zc _ th).rq
      ((X j h1 h2).rk ka (B.Mlat j ka)) := by
    have hq := rhoP_eq_finrank B K.CRm T (cc D large₂ C2 A2 CR wL) j ka hMtop
    unfold ShareRhoP at hRhoP ⊢
    rw [hq] at hRhoP
    exact hRhoP
  exact theorem_zero_of_named_inputs (D := D) (B := B) (P := P) large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW
    h0 nus hC hLat hSup hLAM hQ (G.setZQ rz alz th0 zc _ th) Gc PH Prw Pet Pd
    (fun la => (Qf la).tr G rz alz th0 zc _ th)
    ((tr_TiedW G rz alz th0 zc _ th S Gc Prw).2 hW) ((tr_TiedTh G rz alz th0 zc _ th S Gc).2 hTh)
    hTZ hTQ ((tr_TiedEt G rz alz th0 zc _ th large₂ K.Cf K.Af).2 hEt)
    hDH hDS hDL hPd hRd hRz hRq hPoly
    (fun la => tr_InBasis G rz alz th0 zc _ th la (hB la))
    (fun la => tr_InCurve G rz alz th0 zc _ th (Qf la) (hCu la))
    (fun la => tr_InTie G rz alz th0 zc _ th (Qf la) S (hTie la))
    (fun la => tr_InLiftC G rz alz th0 zc _ th (Qf la) S Gc Prw T (hLC la))
    hIZ
    (fun la => inContainM_of _ la S K.CRm T _
      ((tr_InContainMR G rz alz th0 zc _ th la S K.CRm T _).2 (hIM la)) (hIZ la))
    (tr_CombBound G rz alz th0 zc _ th S _ nus hCB)
    (tr_Heights G rz alz th0 zc _ th Qf Gc PH Prw Pet hHt)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
