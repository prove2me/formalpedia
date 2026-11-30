-- Prove2me | solution 1 for LateralTheory.KummerTheory.LHCut.etale_leray_hirsch_cone_cycle_locally_bounded_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:26.064015+00:00
-- url     : https://prove2.me/submissions/c333b5b2-79b1-4eaa-942d-c4fae3759984

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_5f.hex_88.Def_Development_EtaleCohomology_KummerTheory_EtaleLerayHirschConeSourceComponentVanishesAfter
import Theorems.hex_8c.hex_6e.Thm_LateralTheory_KummerTheory_LHCut_lcv_cD_fst
import Theorems.hex_7d.hex_bb.Thm_LateralTheory_KummerTheory_LHCut_lcv_cD_snd
import Theorems.hex_fe.hex_c2.Thm_LateralTheory_KummerTheory_LHCut_lcv_step1
import Theorems.hex_07.hex_da.Thm_LateralTheory_KummerTheory_LHCut_lcv_step2
import Theorems.hex_df.hex_13.Thm_LateralTheory_KummerTheory_LHCut_etale_leray_hirsch_cone_source_component_vanishes_after_correction
import Theorems.hex_6c.hex_0b.Thm_LateralTheory_KummerTheory_LHCut_etale_leray_hirsch_cone_cycle_with_zero_source_has_closed_complex_part
import Theorems.hex_27.hex_a8.Thm_LateralTheory_KummerTheory_LHCut_lcv_bk
import Theorems.hex_c2.hex_d2.Thm_LateralTheory_KummerTheory_LHCut_lcv_nbhd
import Theorems.hex_26.hex_b0.Thm_LateralTheory_KummerTheory_LHCut_lcv_alg
import Theorems.hex_3a.hex_d3.Thm_LateralTheory_KummerTheory_LHCut_lcv_zc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
namespace LateralTheory.KummerTheory.LHCut
theorem _root_.solution (hD : Dict) (hL : LhSec) (hA : ConeAlg) (q : ℕ) {X S : Scheme.{0}} (p : X ⟶ S) (i : ℤ)
    (r : ℕ → ℕ) (c : ∀ a : ℕ, Fin (r a) → Ht q (sch.obj X) a i)
    (γ : ∀ a : ℕ, Fin (r a) → Sec ((res _ (tw q i)).X (a : ℤ)) X) (hc : ∀ a s, IsCls (c a s) (γ a s)) (M N : ℕ)
    (j₀ j : ℤ) (h : j₀ + 1 = j) (hK : KerLoc q p i r c M N (j + 1)) (hC : CokLoc q p i r c M N j)
    (U : Over S) (x : Cone (res _ (tw q 0)) (res _ (tw q i)) p r M j U)
    (hx : cD (mu q i) p γ j (j + 1) rfl U x = 0) (u : U.left) :
    ∃ (V : Over S) (g : V ⟶ U), Nbhd g u ∧
      ∃ y : Cone (res _ (tw q 0)) (res _ (tw q i)) p r M j₀ V, cD (mu q i) p γ j₀ j h V y = N ^ 2 • cres g x := by
  subst h
  have hγ : Closed γ := fun a s => ((hD _ _ X _).2.2.1 _ _ (hc a s)).1
  have hx1 : dS (J := res _ (tw q 0)) (r := r) (M := M) (j₀ + 1 + 1) (j₀ + 1 + 1 + 1) x.1 = 0 :=
    ((lcv_cD_fst (mu q i) p γ (j₀ + 1) (j₀ + 1 + 1) rfl U x).symm.trans (congrArg Prod.fst hx)).trans Prod.fst_zero
  have hx2 : Phi (mu q i) p γ (j₀ + 1 + 1) (j₀ + 1 + 1) rfl U x.1 =
      Sec.map ((res _ (tw q i)).d (j₀ + 1) (j₀ + 1 + 1)) x.2 :=
    sub_eq_zero.1 (((lcv_cD_snd (mu q i) p γ (j₀ + 1) (j₀ + 1 + 1) rfl U x).symm.trans (congrArg Prod.snd hx)).trans
      Prod.snd_zero)
  obtain ⟨V1, g1, hg1, b1, hb1⟩ := lcv_step1 hD hL q p i r c γ hc M N j₀ hK U x.1 x.2 hx1 hx2 u
  have hz1 := etale_leray_hirsch_cone_source_component_vanishes_after_correction (mu q i) p γ j₀ g1 x N b1 hb1
  have hzc := lcv_zc (mu q i) p γ hA hγ j₀ g1 x hx N (b1, 0)
  have hz2 := etale_leray_hirsch_cone_cycle_with_zero_source_has_closed_complex_part (mu q i) p γ j₀ _ hz1 hzc
  obtain ⟨v1, hv1⟩ := hg1.2
  obtain ⟨V2, g2, hg2, b2, k', hdb2, hk'⟩ := lcv_step2 hD hL q p i r c γ hc M N j₀ hC V1 v1 _ hz2
  exact ⟨V2, g2 ≫ g1, lcv_nbhd g1 g2 u hg1 v1 hv1 hg2, N • cres g2 (b1, 0) + (b2, k'),
    lcv_alg (mu q i) p γ hA hγ j₀ g1 g2 x N (b1, 0) (b2, k') (lcv_bk (mu q i) p γ j₀ g2 _ hz1 N b2 k' hdb2 hk')⟩
end LateralTheory.KummerTheory.LHCut
