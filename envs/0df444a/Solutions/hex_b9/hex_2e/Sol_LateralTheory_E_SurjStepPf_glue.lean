-- Prove2me | solution 1 for LateralTheory.E.SurjStepPf.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:04.389982+00:00
-- url     : https://prove2.me/submissions/e9b80274-7fac-4258-afbe-aa0e09606376

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
import Theorems.hex_94.hex_4f.Thm_LateralTheory_E_SurjStepPf_pc
import Theorems.hex_76.hex_bc.Thm_LateralTheory_E_SurjStepPf_cover
import Theorems.hex_86.hex_7d.Thm_LateralTheory_E_SurjStepPf_phi_fst
import Theorems.hex_4d.hex_0e.Thm_LateralTheory_E_SurjStepPf_phi_snd
import Theorems.hex_4a.hex_96.Thm_LateralTheory_E_SurjStepPf_phi_psi
import Theorems.hex_fe.hex_33.Thm_LateralTheory_E_SurjStepPf_phi_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}
namespace LateralTheory.E.SurjStepPf
theorem _root_.solution (hM : MV) (hH : Hyp) (q : ℕ) {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (i m : ℤ) (V W : S.Opens)
    (hinj : Function.Injective (pull _ (sch.map (fO f p (V ⊓ W))) (tw q i) (m + 1)))
    (hsurj : Function.Surjective (pull _ (sch.map (fO f p (V ⊓ W))) (tw q i) m))
    (y : H (ZMod q) (sch.obj (overO (f ≫ p) (V ⊔ W))) (tw q i) (m + 1))
    (xV : H (ZMod q) (sch.obj (overO p V)) (tw q i) (m + 1)) (xW : H (ZMod q) (sch.obj (overO p W)) (tw q i) (m + 1))
    (hV : pull _ (sch.map (fO f p V)) _ _ xV = pull _ (sch.map (resO (f ≫ p) (le_sup_left : V ≤ V ⊔ W))) _ _ y)
    (hW : pull _ (sch.map (fO f p W)) _ _ xW = pull _ (sch.map (resO (f ≫ p) (le_sup_right : W ≤ V ⊔ W))) _ _ y) :
    ∃ x, pull _ (sch.map (fO f p (V ⊔ W))) _ _ x = y := by
  obtain ⟨δ, hδ, hnat⟩ := hM hH (ZMod q) (tw q i)
  have hX := hδ (resO p (le_sup_left : V ≤ V ⊔ W)) (resO p (le_sup_right : W ≤ V ⊔ W)) (cover p V W)
  have hY := hδ (resO (f ≫ p) (le_sup_left : V ≤ V ⊔ W)) (resO (f ≫ p) (le_sup_right : W ≤ V ⊔ W)) (cover (f ≫ p) V W)
  have e1 : pull _ (sch.map (fO f p (V ⊓ W))) _ _ (pull _ (sch.map (resO p (inf_le_left : V ⊓ W ≤ V))) _ _ xV) =
      pull _ (sch.map (resO (f ≫ p) (inf_le_left.trans le_sup_left : V ⊓ W ≤ V ⊔ W))) _ _ y := by
    rw [← pc, ← fO_res, pc, hV, ← pc, resO_comp]
  have e2 : pull _ (sch.map (fO f p (V ⊓ W))) _ _ (pull _ (sch.map (resO p (inf_le_right : V ⊓ W ≤ W))) _ _ xW) =
      pull _ (sch.map (resO (f ≫ p) (inf_le_left.trans le_sup_left : V ⊓ W ≤ V ⊔ W))) _ _ y := by
    rw [← pc, ← fO_res, pc, hW, ← pc, resO_comp]
  have hI := hinj (e1.trans e2.symm)
  obtain ⟨x0, hx0V, hx0W⟩ := (hX (m + 1)).1 xV xW (by rw [← phi_fst p V W, ← phi_snd p V W, pc, pc, hI])
  have hzV : pull _ (sch.map (resO (f ≫ p) (le_sup_left : V ≤ V ⊔ W))) _ _ (pull _ (sch.map (fO f p (V ⊔ W))) _ _ x0 - y) = 0 := by
    rw [map_sub, ← pc, fO_res, pc, hx0V, hV, sub_self]
  have hzW : pull _ (sch.map (resO (f ≫ p) (le_sup_right : W ≤ V ⊔ W))) _ _ (pull _ (sch.map (fO f p (V ⊔ W))) _ _ x0 - y) = 0 := by
    rw [map_sub, ← pc, fO_res, pc, hx0W, hW, sub_self]
  obtain ⟨w', hw'⟩ := ((hY m).2.2 _).1 ⟨hzV, hzW⟩
  obtain ⟨u, hu⟩ := hsurj (pull _ (sch.map (psi (f ≫ p) V W)) _ _ w')
  have hn := hnat (resO (f ≫ p) (le_sup_left : V ≤ V ⊔ W)) (resO (f ≫ p) (le_sup_right : W ≤ V ⊔ W))
    (resO p (le_sup_left : V ≤ V ⊔ W)) (resO p (le_sup_right : W ≤ V ⊔ W)) (cover (f ≫ p) V W) (cover p V W)
    (fO f p V) (fO f p W) (fO f p (V ⊔ W)) (fO_res f p le_sup_left) (fO_res f p le_sup_right) m
    (pull _ (sch.map (phi p V W)) _ _ u)
  rw [← pc, phi_nat, pc, hu, ← pc, phi_psi] at hn
  rw [CategoryTheory.Functor.map_id, pull_id] at hn
  rw [hw'] at hn
  refine ⟨x0 - δ _ _ m (pull _ (sch.map (phi p V W)) _ _ u), ?_⟩
  rw [map_sub, ← hn, sub_sub_cancel]
end LateralTheory.E.SurjStepPf
