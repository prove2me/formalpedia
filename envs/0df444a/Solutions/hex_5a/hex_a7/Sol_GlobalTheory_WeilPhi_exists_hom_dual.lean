-- Prove2me | solution 1 for GlobalTheory.WeilPhi.exists_hom_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:38.15638+00:00
-- url     : https://prove2.me/submissions/5eca99af-b285-480e-a839-9be6b65c6f78

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice
import Theorems.hex_0d.hex_1a.Thm_GlobalTheory_TateFree_eq_of_forall_pts
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_WeilIntegral_InOpen_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilPhi
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory GlobalTheory.PDivGroup GlobalTheory.CartierDual
namespace GlobalTheory.WeilPhi
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
    [IsIntegrallyClosedIn O C] [IsAlgClosed C] [CharZero C] (G : PDivGroup p O)
    (u : ∀ n, G.A n ⊗[O] G.A n) (h : ∀ n, IsBimul (u n))
    (hl : ∀ (n : ℕ) (y : G.A (n + 1) →ₐ[O] O) (x : G.A n →ₐ[O] O),
      ev y (x.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n)) (u (n + 1)) =
        ev (y.comp (G.mulP n : G.A n →ₐ[O] G.A (n + 1))) x (u n)) :
    ∃ φ : G ⟶ G.dual, ∀ (s s' : G.Tate) (n : ℕ),
      muRoot (pairing G O s (tateMap G G.dual O φ s')) n = ev (s.pt n) (s'.pt n) (u n) := by
  have key : ∀ (n : ℕ) (x : G.A n →ₐ[O] O),
      slice (u (n + 1)) (x.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n)) = G.mulP n (slice (u n) x) :=
    fun n x => TateFree.eq_of_forall_pts O C _ fun y => by
      rw [apply_slice, hl, ← apply_slice]
      rfl
  refine ⟨⟨fun n => contrHom C (h n), fun n => BialgHom.ext fun f =>
    TateFree.eq_of_forall_pts O C _ fun x => ?_⟩, fun s s' n => ?_⟩
  · have h1 := apply_contr (u (n + 1)) f (x.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n))
    rw [key] at h1
    exact h1.trans (apply_contr (u n) (CartierDual.map (G.mulP n) f) x).symm
  · rw [muRoot_pairing, ← apply_slice]
    congr 1
    refine eq_of_forall_apply (R := O) fun f => ?_
    rw [apply_charElem, ← apply_contr]
    rfl
end GlobalTheory.WeilPhi
