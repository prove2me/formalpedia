-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.Q_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:54:38.933512+00:00
-- url     : https://prove2.me/submissions/c6016949-2580-4324-83cc-889bb7934dcd

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_1b.hex_1b.Thm_LateralTheory_E_LocFormPf_res_comp
import Theorems.hex_34.hex_80.Thm_LateralTheory_E_LocFormPf_prim_map_comp
import Theorems.hex_65.hex_28.Thm_LateralTheory_E_LCBijPf_twGen_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U)
    (V W : Scheme.{0}) (k : W ⟶ V) (g : V ⟶ U) (hg : Q q i ζ y V g) : Q q i ζ y W (k ≫ g) := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_⟩
  rw [res_comp, hc, prim_map_comp, ← LateralTheory.E.LCBijPf.twGen_res q i k (ζ.map g.appTop.hom)]
  exact LinearMap.map_smul ((tw q i).obj.map k.op).hom c _
end LateralTheory.E.LocFormPf
