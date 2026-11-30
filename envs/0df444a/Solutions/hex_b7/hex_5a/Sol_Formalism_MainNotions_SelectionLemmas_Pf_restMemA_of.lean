-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restMemA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:22:45.150864+00:00
-- url     : https://prove2.me/submissions/61d673df-98d8-4d24-8f38-e5c5d177c56b

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Theorems.hex_2c.hex_51.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_isSt_Ican
import Theorems.hex_22.hex_cb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_exists_path_decomposition
import Theorems.hex_c5.hex_27.Thm_Formalism_MainNotions_SelectionLemmas_Pf_tangent_degree_zero_at_w
import Theorems.hex_f1.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_thc_restr
import Theorems.hex_09.hex_21.Thm_Formalism_MainNotions_SelectionLemmas_Pf_disc_power_monomial_mem_supported
import Theorems.hex_f4.hex_98.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_Mu_supported
import Theorems.hex_ca.hex_27.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_vg_A
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_0e.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_vec
import Theorems.hex_86.hex_82.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pol_vars_deg
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_21.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_surj
import Theorems.hex_c2.hex_01.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_seg_val
import Theorems.hex_92.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_standard_polynomial_mem_bounds
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6c.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_frp_mem
import Theorems.hex_b0.hex_f0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_geR_of_le
import Theorems.hex_5d.hex_dc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_fr_mem_letters
import Theorems.hex_06.hex_41.Thm_Formalism_MainNotions_SelectionLemmas_Pf_kfr_le
import Theorems.hex_e3.hex_eb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_late
import Theorems.hex_dd.hex_7b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_plHyp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (C₀ : ℝ) : RestMemA C₀ := by
  intro p n' r K _ _ _ X O _ _ _ S hX hLa hk j b hb q
  classical
  have : Fact p.Prime := ⟨hX.prime⟩
  have hV := hX.valid
  have hB2 : admB2 D := hAdm.2.1
  have hA3 : Formalism.MainNotions.CovariantDegrees.DefiniteRankOne D := hAdm.2.2.2.2.2.2.2.2.1
  obtain ⟨dd, b', b'', P, P1, P2, hPμ, h1, h2, hsum, hC, hPATH, hGood, hSt, hu, hd⟩ := exists_path_decomposition D hAdm hX j b q
  have H := plHyp_of X p K hX j _ _ dd hPATH
  have hI' : IsSt P1.mu (Ican P1.mu) := by rw [h1]; exact mem_isSt_Ican H
  have hI'' : IsSt P2.mu q.1.2.1 := by rw [h2]; exact hSt
  have u1 := standard_polynomial_mem_bounds (segLL X.F j) b' (fun th M => (hA3 p O S _ r (segLL X.F j) b' th M).1) P1 _ hI'
  have u2 := standard_polynomial_mem_bounds (segLL X.F j) b'' (fun th M => (hA3 p O S _ K (segLL X.F j) b'' th M).1) P2 _ hI''
  rw [h1] at u1
  rw [h2] at u2
  refine ⟨?_, ?_, ?_⟩
  · unfold Dat.memA
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact disc_power_monomial_mem_supported O j b _ fun a _ => TE.frp_mem hV j a.val a.isLt
    · exact mem_Mu_supported O j _ _ fun a _ => k_fr_mem_letters X.F hV j a.isLt
    · unfold Dat.memPl
      refine mem_supported.mpr fun v hv => ?_
      obtain ⟨u, _, rfl⟩ := mem_vars_rename _ _ (Finset.mem_coe.mp hv)
      exact segE_mem X.F j u.1
  · unfold Dat.memG
    refine mem_supported.mpr fun v hv => ?_
    obtain ⟨u, hu', rfl⟩ := mem_vars_rename _ _ (Finset.mem_coe.mp hv)
    exact ⟨segE_mem X.F j u.1, fun hW => pol_vars_deg u2.1 hu'
      (tangent_degree_zero_at_w hX j P P2 (by rw [h2, hPμ]) u.1 hW)⟩
  · intro x hx hW
    obtain ⟨i, rfl⟩ := segE_surj X.F j hx
    obtain ⟨sA1, sA2, -, -⟩ := seg_val X.F j (Psi O (plPart q.1.1) (Ican (plPart q.1.1))) i
    obtain ⟨-, -, sG3, sG4⟩ := seg_val X.F j (Psi O (tanPart q.1.1) q.1.2.1) i
    have hxl : segE X.F j i ∈ X.toLate j := (mem_late X j _).mpr ⟨hx, hW⟩
    have hM : X.memM K j q.1.1 (segE X.F j i) =
        (if Even (segE X.F j i) then tanPart q.1.1 i.succ 0 else tanPart q.1.1 i.castSucc 0) :=
      (segE_strictMono X.F j).injective.extend_apply _ _ i
    have hWlt : ∀ a : Fin r, X.F.fr (j - 1) a.val < segE X.F j i := by
      intro a
      have h3 : ¬ segE X.F j i ≤ X.F.fr (j - 1) (r - 1) := hW
      have h4 := kfr_le X.F hV (j - 1) (by have := a.isLt; omega : a.val ≤ r - 1) (by have := a.isLt; omega)
      omega
    have vlt := mem_vg_A D hB2 hX O j b q.1 {y | y < segE X.F j i} hWlt (plPart q.1.1 i.castSucc (lastIdx r))
      (by unfold Dat.memPl; rw [sA2]; exact (u1.2 i.castSucc).1)
    have vle := mem_vg_A D hB2 hX O j b q.1 {y | y ≤ segE X.F j i} (fun a => (hWlt a).le)
      (plPart q.1.1 i.succ (lastIdx r)) (by unfold Dat.memPl; rw [sA1]; exact (u1.2 i.succ).1)
    have hCi := hC i
    unfold Formalism.MainNotions.CovariantDegrees.CondC at hCi
    refine ⟨fun he => ⟨?_, ?_⟩, fun he => ⟨?_, ?_⟩, ?_⟩
    · rw [hM, if_pos he]
      unfold Dat.memG
      rw [sG3]; exact (u2.2 i.succ).2
    · refine le_trans (WithTop.coe_le_coe.mpr ?_) vlt
      rw [hM, if_pos he]
      rw [if_pos ((comb_vec X.F j i).mpr he)] at hCi
      omega
    · rw [hM, if_neg he]
      unfold Dat.memG
      rw [sG4]; exact (u2.2 i.castSucc).2
    · refine le_trans (WithTop.coe_le_coe.mpr ?_) vle
      rw [hM, if_neg he]
      rw [if_neg (fun h => he ((comb_vec X.F j i).mp h))] at hCi
      omega
    · refine geR_of_le vlt ?_
      rw [← mem_thc_restr hX j b _ hxl]
      have := (hGood i hW).1
      push_cast
      have hm : (0 : ℝ) ≤ (X.m0 K : ℝ) := Nat.cast_nonneg _
      linarith
end Formalism.MainNotions.SelectionLemmas.Pf
